#include <lean/lean.h>

#include <pthread.h>
#include <sodium.h>
#include <stdint.h>

static pthread_once_t g_sodium_once = PTHREAD_ONCE_INIT;
static int g_sodium_init_rc = -1;

static void pf_sodium_init_cb(void) {
  g_sodium_init_rc = sodium_init();
}

static void pf_ensure_sodium(void) {
  if (pthread_once(&g_sodium_once, pf_sodium_init_cb) != 0 || g_sodium_init_rc < 0) {
    lean_internal_panic("polyfun-server-crypto: sodium_init() failed");
  }
}

LEAN_EXPORT lean_obj_res polyfun_sodium_sha256(b_lean_obj_arg input) {
  pf_ensure_sodium();
  size_t len = lean_sarray_size(input);
  const unsigned char *ptr = lean_sarray_cptr(input);
  lean_obj_res out = lean_alloc_sarray(
      1, crypto_hash_sha256_BYTES, crypto_hash_sha256_BYTES);
  crypto_hash_sha256(lean_sarray_cptr(out), ptr, (unsigned long long)len);
  return out;
}

LEAN_EXPORT lean_obj_res polyfun_sodium_hmac_sha256(
    b_lean_obj_arg key, b_lean_obj_arg msg) {
  pf_ensure_sodium();
  size_t key_len = lean_sarray_size(key);
  size_t msg_len = lean_sarray_size(msg);
  const unsigned char *key_ptr = lean_sarray_cptr(key);
  const unsigned char *msg_ptr = lean_sarray_cptr(msg);

  crypto_auth_hmacsha256_state state;
  crypto_auth_hmacsha256_init(&state, key_ptr, key_len);
  crypto_auth_hmacsha256_update(&state, msg_ptr, (unsigned long long)msg_len);

  lean_obj_res out = lean_alloc_sarray(
      1, crypto_auth_hmacsha256_BYTES, crypto_auth_hmacsha256_BYTES);
  crypto_auth_hmacsha256_final(&state, lean_sarray_cptr(out));
  sodium_memzero(&state, sizeof(state));
  return out;
}

LEAN_EXPORT uint8_t polyfun_sodium_ct_eq(
    b_lean_obj_arg a, b_lean_obj_arg b) {
  pf_ensure_sodium();
  size_t len_a = lean_sarray_size(a);
  size_t len_b = lean_sarray_size(b);
  if (len_a != len_b) {
    return 0;
  }
  if (len_a == 0) {
    return 1;
  }
  return sodium_memcmp(lean_sarray_cptr(a), lean_sarray_cptr(b), len_a) == 0 ? 1 : 0;
}
