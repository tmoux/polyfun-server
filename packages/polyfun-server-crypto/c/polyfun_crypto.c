#include <lean/lean.h>

#include <limits.h>
#include <pthread.h>
#include <sodium.h>
#include <stdint.h>
#include <string.h>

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

static int has_embedded_nul(b_lean_obj_arg s) {
  size_t len = lean_string_size(s);
  return len > 0 && strlen(lean_string_cstr(s)) != (len - 1);
}

static lean_obj_res mk_io_err(const char *msg) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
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

static int valid_argon2id_params(uint64_t opslimit, uint64_t memlimit) {
  return opslimit >= crypto_pwhash_argon2id_OPSLIMIT_MIN &&
         opslimit <= crypto_pwhash_argon2id_OPSLIMIT_MAX &&
         memlimit >= crypto_pwhash_argon2id_MEMLIMIT_MIN &&
         memlimit <= (uint64_t)SIZE_MAX &&
         (size_t)memlimit <= crypto_pwhash_argon2id_MEMLIMIT_MAX;
}

LEAN_EXPORT lean_obj_res polyfun_sodium_pwhash_str(
    b_lean_obj_arg password, uint64_t opslimit, uint64_t memlimit, lean_obj_arg world) {
  (void)world;
  pf_ensure_sodium();
  if (!valid_argon2id_params(opslimit, memlimit)) {
    return mk_io_err("invalid Argon2id opslimit or memlimit");
  }
  size_t sz = lean_string_size(password);
  size_t pw_len = sz > 0 ? sz - 1 : 0;
  char out[crypto_pwhash_STRBYTES];
  int rc = crypto_pwhash_str_alg(
      out, lean_string_cstr(password), (unsigned long long)pw_len,
      (unsigned long long)opslimit, (size_t)memlimit, crypto_pwhash_ALG_ARGON2ID13);
  if (rc != 0) {
    sodium_memzero(out, sizeof(out));
    return mk_io_err("Argon2id password hashing failed");
  }
  lean_obj_res res = lean_mk_string(out);
  sodium_memzero(out, sizeof(out));
  return lean_io_result_mk_ok(res);
}

LEAN_EXPORT lean_obj_res polyfun_sodium_pwhash_str_verify(
    b_lean_obj_arg stored_hash, b_lean_obj_arg password, lean_obj_arg world) {
  (void)world;
  pf_ensure_sodium();
  size_t hsz = lean_string_size(stored_hash);
  size_t hlen = hsz > 0 ? hsz - 1 : 0;
  if (hlen == 0 || hlen >= crypto_pwhash_STRBYTES || has_embedded_nul(stored_hash)) {
    return lean_io_result_mk_ok(lean_box(0));
  }
  char hbuf[crypto_pwhash_STRBYTES];
  memset(hbuf, 0, sizeof(hbuf));
  memcpy(hbuf, lean_string_cstr(stored_hash), hlen);
  size_t psz = lean_string_size(password);
  size_t pw_len = psz > 0 ? psz - 1 : 0;
  int rc = crypto_pwhash_str_verify(
      hbuf, lean_string_cstr(password), (unsigned long long)pw_len);
  sodium_memzero(hbuf, sizeof(hbuf));
  return lean_io_result_mk_ok(lean_box(rc == 0 ? 1 : 0));
}

LEAN_EXPORT lean_obj_res polyfun_sodium_pwhash_str_needs_rehash(
    b_lean_obj_arg stored_hash, uint64_t opslimit, uint64_t memlimit, lean_obj_arg world) {
  (void)world;
  pf_ensure_sodium();
  if (!valid_argon2id_params(opslimit, memlimit)) {
    return mk_io_err("invalid Argon2id opslimit or memlimit");
  }
  size_t hsz = lean_string_size(stored_hash);
  size_t hlen = hsz > 0 ? hsz - 1 : 0;
  if (hlen == 0 || hlen >= crypto_pwhash_STRBYTES || has_embedded_nul(stored_hash)) {
    return lean_io_result_mk_ok(lean_box(1));
  }
  char hbuf[crypto_pwhash_STRBYTES];
  memset(hbuf, 0, sizeof(hbuf));
  memcpy(hbuf, lean_string_cstr(stored_hash), hlen);
  int rc = crypto_pwhash_str_needs_rehash(
      hbuf, (unsigned long long)opslimit, (size_t)memlimit);
  sodium_memzero(hbuf, sizeof(hbuf));
  return lean_io_result_mk_ok(lean_box(rc != 0 ? 1 : 0));
}
