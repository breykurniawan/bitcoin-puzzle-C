#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <time.h>
#include <unistd.h>
#include <stdatomic.h>
#include <openssl/sha.h>
#include <openssl/ripemd.h>
#include <openssl/ec.h>
#include <openssl/obj_mac.h>
#include <openssl/bn.h>
#include <openssl/rand.h>

// ==============================================================================
// CONFIGURATION
// ==============================================================================

#define CORES_TO_USE 8  // Number of CPU cores to use
#define PUZZLE_FILE "puzzle.txt"
#define MIN_KEY 1073741824ULL  // 2^30
#define MAX_KEY 2147483647ULL  // 2^31 - 1
#define BATCH_SIZE 80000
#define SEARCH_COMPRESSED_ONLY 1

// ==============================================================================
// GLOBAL VARIABLES
// ==============================================================================

typedef struct {
    char **addresses;
    int count;
} PuzzleAddresses;

PuzzleAddresses puzzle_addresses;
atomic_ulong key_counter = 0;
atomic_int found_flag = 0;
pthread_mutex_t lock;

// ==============================================================================
// COLOR DEFINITIONS
// ==============================================================================

#define C_CYAN "\033[36m"
#define C_RED "\033[31m"
#define C_GREEN "\033[32m"
#define C_RESET "\033[0;0;39m"

// ==============================================================================
// HELPER FUNCTIONS
// ==============================================================================

char* format_time(time_t seconds) {
    static char buffer[10];
    int hours = seconds / 3600;
    int minutes = (seconds % 3600) / 60;
    int secs = seconds % 60;
    snprintf(buffer, sizeof(buffer), "%02d:%02d:%02d", hours, minutes, secs);
    return buffer;
}

// Base58 encoding function
void base58_encode(const unsigned char *input, int len, char *output) {
    static const char base58_chars[] = 
        "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    
    unsigned char *buffer = malloc(len * 2);
    memset(buffer, 0, len * 2);
    
    int i, j;
    for (i = 0; i < len; i++) {
        unsigned int carry = input[i];
        for (j = len * 2 - 1; j >= 0; j--) {
            carry += 256 * buffer[j];
            buffer[j] = carry % 58;
            carry /= 58;
        }
    }
    
    // Skip leading zeros
    for (i = 0; i < len * 2 && buffer[i] == 0; i++);
    
    // Encode to base58
    for (j = 0; i < len * 2; i++, j++) {
        output[j] = base58_chars[buffer[i]];
    }
    output[j] = '\0';
    
    free(buffer);
}

// Generate Bitcoin address from private key
void generate_address(const BIGNUM *priv_key, int compressed, char *address) {
    EC_KEY *key = EC_KEY_new_by_curve_name(NID_secp256k1);
    EC_KEY_set_private_key(key, priv_key);
    
    // Generate public key
    const EC_GROUP *group = EC_KEY_get0_group(key);
    EC_POINT *pub_key = EC_POINT_new(group);
    EC_POINT_mul(group, pub_key, priv_key, NULL, NULL, NULL);
    EC_KEY_set_public_key(key, pub_key);
    
    // Convert to byte array
    unsigned char *pub_key_bytes = NULL;
    size_t pub_key_len = EC_KEY_key2buf(key, compressed ? POINT_CONVERSION_COMPRESSED : POINT_CONVERSION_UNCOMPRESSED, &pub_key_bytes, NULL);
    
    // SHA-256 hash
    unsigned char sha256_hash[SHA256_DIGEST_LENGTH];
    SHA256(pub_key_bytes, pub_key_len, sha256_hash);
    
    // RIPEMD-160 hash
    unsigned char ripemd160_hash[RIPEMD160_DIGEST_LENGTH];
    RIPEMD160(sha256_hash, SHA256_DIGEST_LENGTH, ripemd160_hash);
    
    // Add version byte (0x00 for mainnet)
    unsigned char extended_ripemd[RIPEMD160_DIGEST_LENGTH + 1];
    extended_ripemd[0] = 0x00;
    memcpy(extended_ripemd + 1, ripemd160_hash, RIPEMD160_DIGEST_LENGTH);
    
    // Double SHA-256 for checksum
    unsigned char checksum_hash1[SHA256_DIGEST_LENGTH];
    SHA256(extended_ripemd, RIPEMD160_DIGEST_LENGTH + 1, checksum_hash1);
    
    unsigned char checksum_hash2[SHA256_DIGEST_LENGTH];
    SHA256(checksum_hash1, SHA256_DIGEST_LENGTH, checksum_hash2);
    
    // Combine extended RIPEMD with checksum
    unsigned char binary_address[RIPEMD160_DIGEST_LENGTH + 5];
    memcpy(binary_address, extended_ripemd, RIPEMD160_DIGEST_LENGTH + 1);
    memcpy(binary_address + RIPEMD160_DIGEST_LENGTH + 1, checksum_hash2, 4);
    
    // Base58 encode
    base58_encode(binary_address, RIPEMD160_DIGEST_LENGTH + 5, address);
    
    // Clean up
    OPENSSL_free(pub_key_bytes);
    EC_POINT_free(pub_key);
    EC_KEY_free(key);
}

// Convert private key to WIF format
void private_key_to_wif(const BIGNUM *priv_key, int compressed, char *wif) {
    unsigned char priv_key_bytes[32];
    BN_bn2bin(priv_key, priv_key_bytes);
    
    // Add version byte (0x80 for mainnet) and compression flag if needed
    int data_len = compressed ? 33 : 32;
    unsigned char extended_priv_key[data_len + 1];
    extended_priv_key[0] = 0x80;
    memcpy(extended_priv_key + 1, priv_key_bytes, 32);
    
    if (compressed) {
        extended_priv_key[33] = 0x01;
    }
    
    // Double SHA-256 for checksum
    unsigned char checksum_hash1[SHA256_DIGEST_LENGTH];
    SHA256(extended_priv_key, data_len + 1, checksum_hash1);
    
    unsigned char checksum_hash2[SHA256_DIGEST_LENGTH];
    SHA256(checksum_hash1, SHA256_DIGEST_LENGTH, checksum_hash2);
    
    // Combine extended private key with checksum
    unsigned char binary_wif[data_len + 5];
    memcpy(binary_wif, extended_priv_key, data_len + 1);
    memcpy(binary_wif + data_len + 1, checksum_hash2, 4);
    
    // Base58 encode
    base58_encode(binary_wif, data_len + 5, wif);
}

// Convert private key to hex - FIXED VERSION
char* private_key_to_hex(const BIGNUM *priv_key) {
    return BN_bn2hex(priv_key);
}

// ==============================================================================
// WORKER FUNCTION
// ==============================================================================

void* worker(void *arg) {
    long pid = (long)arg;
    printf("%s[WORKER %ld] Starting work... Compressed-Only Mode: %d%s\n", 
           C_CYAN, pid, SEARCH_COMPRESSED_ONLY, C_RESET);
    
    BIGNUM *min_key = BN_new();
    BIGNUM *max_key = BN_new();
    BIGNUM *range = BN_new();
    BN_set_word(min_key, MIN_KEY);
    BN_set_word(max_key, MAX_KEY);
    BN_sub(range, max_key, min_key);
    
    BIGNUM *random_int = BN_new();
    unsigned char rand_buf[32];
    
    while (!atomic_load(&found_flag)) {
        for (int i = 0; i < BATCH_SIZE && !atomic_load(&found_flag); i++) {
            // Generate random private key
            RAND_bytes(rand_buf, sizeof(rand_buf));
            BN_bin2bn(rand_buf, sizeof(rand_buf), random_int);
            BN_mod(random_int, random_int, range, NULL);
            BN_add(random_int, random_int, min_key);
            
            // Generate compressed address
            char address[50];
            generate_address(random_int, 1, address);
            
            // Check if address is in puzzle list
            for (int j = 0; j < puzzle_addresses.count; j++) {
                if (strcmp(address, puzzle_addresses.addresses[j]) == 0) {
                    // Found a match
                    pthread_mutex_lock(&lock);
                    
                    char wif[60];
                    private_key_to_wif(random_int, 1, wif);
                    
                    char *hex = private_key_to_hex(random_int);
                    
                    printf("\n\n%s🎉🎉🎉 CONGRATULATIONS! KEY FOUND BY WORKER %ld! 🎉🎉🎉%s\n", C_GREEN, pid, C_RESET);
                    printf("  %sAddress  : %s%s\n", C_GREEN, C_RESET, address);
                    printf("  %sWIF (Compressed): %s%s\n", C_GREEN, C_RESET, wif);
                    printf("  %sHex Key : %s%s\n", C_GREEN, C_RESET, hex);
                    
                    FILE *f = fopen("WINNER-COMPRESSED.txt", "a");
                    if (f) {
                        fprintf(f, "Address: %s\n", address);
                        fprintf(f, "WIF: %s\n", wif);
                        fprintf(f, "Hex: %s\n", hex);
                        
                        char *int_str = BN_bn2dec(random_int);
                        fprintf(f, "Int: %s\n", int_str);
                        OPENSSL_free(int_str);
                        
                        fprintf(f, "--------------------\n");
                        fclose(f);
                    }
                    
                    OPENSSL_free(hex);
                    atomic_store(&found_flag, 1);
                    pthread_mutex_unlock(&lock);
                    
                    BN_free(min_key);
                    BN_free(max_key);
                    BN_free(range);
                    BN_free(random_int);
                    
                    return NULL;
                }
            }
            
            // If not compressed only, check uncompressed address
            if (!SEARCH_COMPRESSED_ONLY) {
                generate_address(random_int, 0, address);
                
                for (int j = 0; j < puzzle_addresses.count; j++) {
                    if (strcmp(address, puzzle_addresses.addresses[j]) == 0) {
                        // Found a match
                        pthread_mutex_lock(&lock);
                        
                        char wif[60];
                        private_key_to_wif(random_int, 0, wif);
                        
                        char *hex = private_key_to_hex(random_int);
                        
                        printf("\n\n%s🎉🎉🎉 CONGRATULATIONS! KEY FOUND BY WORKER %ld! 🎉🎉🎉%s\n", C_GREEN, pid, C_RESET);
                        printf("  %sAddress  : %s%s\n", C_GREEN, C_RESET, address);
                        printf("  %sWIF (Uncompressed): %s%s\n", C_GREEN, C_RESET, wif);
                        printf("  %sHex Key : %s%s\n", C_GREEN, C_RESET, hex);
                        
                        FILE *f = fopen("WINNER-UNCOMPRESSED.txt", "a");
                        if (f) {
                            fprintf(f, "Address: %s\n", address);
                            fprintf(f, "WIF: %s\n", wif);
                            fprintf(f, "Hex: %s\n", hex);
                            
                            char *int_str = BN_bn2dec(random_int);
                            fprintf(f, "Int: %s\n", int_str);
                            OPENSSL_free(int_str);
                            
                            fprintf(f, "--------------------\n");
                            fclose(f);
                        }
                        
                        OPENSSL_free(hex);
                        atomic_store(&found_flag, 1);
                        pthread_mutex_unlock(&lock);
                        
                        BN_free(min_key);
                        BN_free(max_key);
                        BN_free(range);
                        BN_free(random_int);
                        
                        return NULL;
                    }
                }
            }
        }
        
        // Update counter after processing batch
        atomic_fetch_add(&key_counter, BATCH_SIZE);
    }
    
    BN_free(min_key);
    BN_free(max_key);
    BN_free(range);
    BN_free(random_int);
    
    return NULL;
}

// ==============================================================================
// MAIN FUNCTION
// ==============================================================================

int main() {
    time_t start_time = time(NULL);
    pthread_mutex_init(&lock, NULL);
    
    // Load puzzle addresses
    FILE *file = fopen(PUZZLE_FILE, "r");
    if (!file) {
        printf("%sError: File '%s' not found.%s\n", C_RED, PUZZLE_FILE, C_RESET);
        return 1;
    }
    
    // Count lines in file
    int count = 0;
    char ch;
    while (!feof(file)) {
        ch = fgetc(file);
        if (ch == '\n') count++;
    }
    rewind(file);
    
    // Allocate memory for addresses
    puzzle_addresses.addresses = malloc(count * sizeof(char*));
    puzzle_addresses.count = 0;
    
    // Read addresses
    char line[100];
    while (fgets(line, sizeof(line), file)) {
        // Remove newline character
        line[strcspn(line, "\n")] = 0;
        
        // Allocate memory and copy address
        puzzle_addresses.addresses[puzzle_addresses.count] = malloc(strlen(line) + 1);
        strcpy(puzzle_addresses.addresses[puzzle_addresses.count], line);
        puzzle_addresses.count++;
    }
    fclose(file);
    
    printf("%sSuccessfully loaded %d addresses from '%s'.%s\n", 
           C_GREEN, puzzle_addresses.count, PUZZLE_FILE, C_RESET);
    
    // Create worker threads
    pthread_t threads[CORES_TO_USE];
    for (long i = 0; i < CORES_TO_USE; i++) {
        pthread_create(&threads[i], NULL, worker, (void*)i);
    }
    
    // Monitor progress
    printf("%sStarting %d search processes with batch size %d...%s\n", 
           C_CYAN, CORES_TO_USE, BATCH_SIZE, C_RESET);
    
    while (!atomic_load(&found_flag)) {
        sleep(1);
        time_t elapsed_time = time(NULL) - start_time;
        
        if (elapsed_time == 0) continue;
        
        unsigned long current_keys = atomic_load(&key_counter);
        double keys_per_second = (double)current_keys / elapsed_time;
        
        printf("\r%sElapsed Time: %s%s | %sTotal Keys: %s%lu | %sSpeed: %s%.2f keys/second%s", 
               C_CYAN, C_RESET, format_time(elapsed_time),
               C_CYAN, C_RESET, current_keys,
               C_GREEN, C_RESET, keys_per_second, C_RESET);
        fflush(stdout);
    }
    
    // Wait for all threads to finish
    for (int i = 0; i < CORES_TO_USE; i++) {
        pthread_join(threads[i], NULL);
    }
    
    // Clean up
    for (int i = 0; i < puzzle_addresses.count; i++) {
        free(puzzle_addresses.addresses[i]);
    }
    free(puzzle_addresses.addresses);
    
    time_t total_time = time(NULL) - start_time;
    printf("\n%sProgram completed. Total runtime: %s%s%s\n", 
           C_GREEN, C_RESET, format_time(total_time), C_RESET);
    
    pthread_mutex_destroy(&lock);
    return 0;
}
