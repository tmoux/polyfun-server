#include <lean/lean.h>

#include <arpa/inet.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <openssl/bio.h>
#include <openssl/err.h>
#include <openssl/ssl.h>
#include <openssl/x509v3.h>

#define PF_TLS_MAX_IO_CHUNK 0x40000000U

typedef struct {
  SSL_CTX *ctx;
} pf_tls_server_ctx;

typedef struct {
  SSL_CTX *ctx;
  int insecure_skip_verify;
} pf_tls_client_ctx;

typedef struct {
  pthread_mutex_t mu;
  SSL *ssl;
  BIO *rbio;
  BIO *wbio;
  int closed;
} pf_tls_engine;

static lean_external_class *g_server_ctx_class = NULL;
static lean_external_class *g_client_ctx_class = NULL;
static lean_external_class *g_engine_class = NULL;
static pthread_once_t g_init_once = PTHREAD_ONCE_INIT;

static int has_embedded_nul(b_lean_obj_arg s) {
  size_t len = lean_string_size(s);
  return len > 0 && strlen(lean_string_cstr(s)) != (len - 1);
}

static lean_obj_res mk_io_err(const char *msg) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

static lean_obj_res mk_ssl_err(const char *prefix) {
  unsigned long code = ERR_get_error();
  char detail[256];
  if (code != 0) {
    ERR_error_string_n(code, detail, sizeof(detail));
  } else {
    snprintf(detail, sizeof(detail), "unknown OpenSSL error");
  }
  ERR_clear_error();
  char buf[384];
  snprintf(buf, sizeof(buf), "%s: %s", prefix, detail);
  return mk_io_err(buf);
}

static lean_obj_res mk_pair(lean_obj_arg a, lean_obj_arg b) {
  lean_object *p = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p, 0, a);
  lean_ctor_set(p, 1, b);
  return p;
}

static const char *strip_brackets(const char *s, char *out, size_t out_len) {
  size_t n = strlen(s);
  if (n >= 2 && s[0] == '[' && s[n - 1] == ']' && (n - 2) < out_len) {
    memcpy(out, s + 1, n - 2);
    out[n - 2] = '\0';
    return out;
  }
  return s;
}

static void noop_foreach(void *mod, b_lean_obj_arg fn) {
  (void)mod;
  (void)fn;
}

static void server_ctx_finalize(void *ptr) {
  pf_tls_server_ctx *s = (pf_tls_server_ctx *)ptr;
  if (s) {
    if (s->ctx) SSL_CTX_free(s->ctx);
    free(s);
  }
}

static void client_ctx_finalize(void *ptr) {
  pf_tls_client_ctx *c = (pf_tls_client_ctx *)ptr;
  if (c) {
    if (c->ctx) SSL_CTX_free(c->ctx);
    free(c);
  }
}

static void engine_finalize(void *ptr) {
  pf_tls_engine *e = (pf_tls_engine *)ptr;
  if (e) {
    pthread_mutex_lock(&e->mu);
    if (e->ssl) {
      SSL_free(e->ssl);
      e->ssl = NULL;
      e->rbio = NULL;
      e->wbio = NULL;
    }
    pthread_mutex_unlock(&e->mu);
    pthread_mutex_destroy(&e->mu);
    free(e);
  }
}

static void ensure_classes_impl(void) {
  g_server_ctx_class = lean_register_external_class(server_ctx_finalize, noop_foreach);
  g_client_ctx_class = lean_register_external_class(client_ctx_finalize, noop_foreach);
  g_engine_class = lean_register_external_class(engine_finalize, noop_foreach);
}

static void ensure_classes(void) {
  pthread_once(&g_init_once, ensure_classes_impl);
}

static lean_obj_res create_engine_with_bios(SSL *ssl) {
  BIO *rbio = BIO_new(BIO_s_mem());
  BIO *wbio = BIO_new(BIO_s_mem());
  if (!rbio || !wbio) {
    if (rbio) BIO_free(rbio);
    if (wbio) BIO_free(wbio);
    SSL_free(ssl);
    return mk_ssl_err("BIO_new(BIO_s_mem) failed");
  }
  /* Empty memory BIO must signal WANT_READ instead of EOF. */
  BIO_set_mem_eof_return(rbio, -1);
  BIO_set_mem_eof_return(wbio, -1);
  SSL_set_bio(ssl, rbio, wbio);

  pf_tls_engine *eng = (pf_tls_engine *)calloc(1, sizeof(*eng));
  if (!eng) {
    SSL_free(ssl);
    return mk_io_err("out of memory");
  }
  if (pthread_mutex_init(&eng->mu, NULL) != 0) {
    SSL_free(ssl);
    free(eng);
    return mk_io_err("failed to initialize TLS engine mutex");
  }
  eng->ssl = ssl;
  eng->rbio = rbio;
  eng->wbio = wbio;
  eng->closed = 0;
  return lean_io_result_mk_ok(lean_alloc_external(g_engine_class, eng));
}

LEAN_EXPORT lean_obj_res polyfun_tls_server_ctx_new(b_lean_obj_arg cert_pem,
                                                    b_lean_obj_arg key_pem,
                                                    lean_obj_arg world) {
  (void)world;
  ensure_classes();
  if (has_embedded_nul(cert_pem) || has_embedded_nul(key_pem)) {
    return mk_io_err("certificate or key path contains embedded NUL byte");
  }
  ERR_clear_error();
  SSL_CTX *ctx = SSL_CTX_new(TLS_server_method());
  if (!ctx) return mk_ssl_err("SSL_CTX_new (server) failed");
  uint64_t opts = SSL_OP_NO_COMPRESSION | SSL_OP_NO_RENEGOTIATION |
                  SSL_OP_CIPHER_SERVER_PREFERENCE;
  long modes = SSL_MODE_ENABLE_PARTIAL_WRITE | SSL_MODE_ACCEPT_MOVING_WRITE_BUFFER |
               SSL_MODE_RELEASE_BUFFERS;
  SSL_CTX_set_options(ctx, opts);
  SSL_CTX_set_mode(ctx, modes);
  if (SSL_CTX_set_min_proto_version(ctx, TLS1_2_VERSION) != 1 ||
      SSL_CTX_use_certificate_chain_file(ctx, lean_string_cstr(cert_pem)) != 1 ||
      SSL_CTX_use_PrivateKey_file(ctx, lean_string_cstr(key_pem), SSL_FILETYPE_PEM) != 1 ||
      SSL_CTX_check_private_key(ctx) != 1) {
    lean_obj_res err = mk_ssl_err("failed to configure TLS server context");
    SSL_CTX_free(ctx);
    return err;
  }
  pf_tls_server_ctx *wrap = (pf_tls_server_ctx *)calloc(1, sizeof(*wrap));
  if (!wrap) {
    SSL_CTX_free(ctx);
    return mk_io_err("out of memory");
  }
  wrap->ctx = ctx;
  return lean_io_result_mk_ok(lean_alloc_external(g_server_ctx_class, wrap));
}

LEAN_EXPORT lean_obj_res polyfun_tls_client_ctx_new(b_lean_obj_arg ca_opt_obj,
                                                    uint8_t insecure_skip_verify,
                                                    lean_obj_arg world) {
  (void)world;
  ensure_classes();
  if (!lean_is_scalar(ca_opt_obj) && has_embedded_nul(lean_ctor_get(ca_opt_obj, 0))) {
    return mk_io_err("caCertPemPath contains embedded NUL byte");
  }
  ERR_clear_error();
  SSL_CTX *ctx = SSL_CTX_new(TLS_client_method());
  if (!ctx) return mk_ssl_err("SSL_CTX_new (client) failed");
  uint64_t opts = SSL_OP_NO_COMPRESSION | SSL_OP_NO_RENEGOTIATION;
  long modes = SSL_MODE_ENABLE_PARTIAL_WRITE | SSL_MODE_ACCEPT_MOVING_WRITE_BUFFER |
               SSL_MODE_RELEASE_BUFFERS;
  SSL_CTX_set_options(ctx, opts);
  SSL_CTX_set_mode(ctx, modes);
  if (SSL_CTX_set_min_proto_version(ctx, TLS1_2_VERSION) != 1) {
    lean_obj_res err = mk_ssl_err("SSL_CTX_set_min_proto_version failed");
    SSL_CTX_free(ctx);
    return err;
  }
  if (insecure_skip_verify) {
    SSL_CTX_set_verify(ctx, SSL_VERIFY_NONE, NULL);
  } else {
    SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER, NULL);
    SSL_CTX_set_verify_depth(ctx, 10);
    int ca_ok = !lean_is_scalar(ca_opt_obj)
      ? SSL_CTX_load_verify_locations(ctx, lean_string_cstr(lean_ctor_get(ca_opt_obj, 0)), NULL)
      : SSL_CTX_set_default_verify_paths(ctx);
    if (ca_ok != 1) {
      lean_obj_res err = mk_ssl_err("failed to load CA trust store");
      SSL_CTX_free(ctx);
      return err;
    }
  }
  pf_tls_client_ctx *wrap = (pf_tls_client_ctx *)calloc(1, sizeof(*wrap));
  if (!wrap) {
    SSL_CTX_free(ctx);
    return mk_io_err("out of memory");
  }
  wrap->ctx = ctx;
  wrap->insecure_skip_verify = insecure_skip_verify ? 1 : 0;
  return lean_io_result_mk_ok(lean_alloc_external(g_client_ctx_class, wrap));
}

LEAN_EXPORT lean_obj_res polyfun_tls_engine_new_server(b_lean_obj_arg ctx_obj,
                                                       lean_obj_arg world) {
  (void)world;
  pf_tls_server_ctx *sctx = (pf_tls_server_ctx *)lean_get_external_data(ctx_obj);
  ERR_clear_error();
  SSL *ssl = SSL_new(sctx->ctx);
  if (!ssl) return mk_ssl_err("SSL_new (server) failed");
  SSL_set_accept_state(ssl);
  return create_engine_with_bios(ssl);
}

LEAN_EXPORT lean_obj_res polyfun_tls_engine_new_client(b_lean_obj_arg ctx_obj,
                                                       b_lean_obj_arg sni_obj,
                                                       lean_obj_arg world) {
  (void)world;
  if (has_embedded_nul(sni_obj)) {
    return mk_io_err("serverName contains embedded NUL byte");
  }
  pf_tls_client_ctx *cctx = (pf_tls_client_ctx *)lean_get_external_data(ctx_obj);
  char sni_buf[256];
  const char *sni = strip_brackets(lean_string_cstr(sni_obj), sni_buf, sizeof(sni_buf));
  if (!cctx->insecure_skip_verify && sni[0] == '\0') {
    return mk_io_err("serverName must be non-empty when TLS verification is enabled");
  }
  ERR_clear_error();
  SSL *ssl = SSL_new(cctx->ctx);
  if (!ssl) return mk_ssl_err("SSL_new (client) failed");
  SSL_set_connect_state(ssl);
  if (sni[0] != '\0') {
    struct in_addr v4;
    struct in6_addr v6;
    int is_ip = (inet_pton(AF_INET, sni, &v4) == 1) || (inet_pton(AF_INET6, sni, &v6) == 1);
    if (!is_ip && SSL_set_tlsext_host_name(ssl, sni) != 1) {
      lean_obj_res err = mk_ssl_err("failed to set TLS SNI server name");
      SSL_free(ssl);
      return err;
    }
    if (!cctx->insecure_skip_verify) {
      X509_VERIFY_PARAM *param = SSL_get0_param(ssl);
      X509_VERIFY_PARAM_set_hostflags(param, X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS);
      int ok = is_ip ? X509_VERIFY_PARAM_set1_ip_asc(param, sni)
                     : X509_VERIFY_PARAM_set1_host(param, sni, 0);
      if (ok != 1) {
        lean_obj_res err = mk_ssl_err("failed to configure TLS peer identity verification");
        SSL_free(ssl);
        return err;
      }
    }
  }
  return create_engine_with_bios(ssl);
}

LEAN_EXPORT lean_obj_res polyfun_tls_engine_feed(b_lean_obj_arg eng_obj,
                                                 b_lean_obj_arg data_obj,
                                                 lean_obj_arg world) {
  (void)world;
  pf_tls_engine *eng = (pf_tls_engine *)lean_get_external_data(eng_obj);
  const uint8_t *ptr = lean_sarray_cptr(data_obj);
  size_t remaining = lean_sarray_size(data_obj);
  pthread_mutex_lock(&eng->mu);
  if (eng->closed || !eng->ssl) {
    pthread_mutex_unlock(&eng->mu);
    return mk_io_err("TLS engine closed");
  }
  while (remaining > 0) {
    int chunk = remaining > (size_t)PF_TLS_MAX_IO_CHUNK
      ? (int)PF_TLS_MAX_IO_CHUNK : (int)remaining;
    ERR_clear_error();
    int n = BIO_write(eng->rbio, ptr, chunk);
    if (n <= 0) {
      lean_obj_res err = mk_ssl_err("TLS BIO_write failed");
      pthread_mutex_unlock(&eng->mu);
      return err;
    }
    ptr += n;
    remaining -= (size_t)n;
  }
  pthread_mutex_unlock(&eng->mu);
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res polyfun_tls_engine_handshake_step(b_lean_obj_arg eng_obj,
                                                           lean_obj_arg world) {
  (void)world;
  pf_tls_engine *eng = (pf_tls_engine *)lean_get_external_data(eng_obj);
  pthread_mutex_lock(&eng->mu);
  if (eng->closed || !eng->ssl) {
    pthread_mutex_unlock(&eng->mu);
    return mk_io_err("TLS engine closed");
  }
  ERR_clear_error();
  int rc = SSL_do_handshake(eng->ssl);
  int has_out = BIO_ctrl_pending(eng->wbio) > 0 ? 1 : 0;
  if (rc == 1) {
    pthread_mutex_unlock(&eng->mu);
    return lean_io_result_mk_ok(mk_pair(lean_box(1), lean_box((size_t)has_out)));
  }
  int err = SSL_get_error(eng->ssl, rc);
  if (err == SSL_ERROR_WANT_READ || err == SSL_ERROR_WANT_WRITE) {
    pthread_mutex_unlock(&eng->mu);
    return lean_io_result_mk_ok(mk_pair(lean_box(0), lean_box((size_t)has_out)));
  }
  long vres = SSL_get_verify_result(eng->ssl);
  int is_srv = SSL_is_server(eng->ssl);
  pthread_mutex_unlock(&eng->mu);
  if (!is_srv && vres != X509_V_OK) {
    ERR_clear_error();
    char buf[256];
    snprintf(buf, sizeof(buf), "TLS certificate verification failed: %s",
             X509_verify_cert_error_string(vres));
    return mk_io_err(buf);
  }
  return mk_ssl_err("TLS handshake failed");
}

LEAN_EXPORT lean_obj_res polyfun_tls_engine_read(b_lean_obj_arg eng_obj,
                                                 uint32_t max_bytes,
                                                 lean_obj_arg world) {
  (void)world;
  if (max_bytes == 0) max_bytes = 1;
  if (max_bytes > PF_TLS_MAX_IO_CHUNK) max_bytes = PF_TLS_MAX_IO_CHUNK;
  pf_tls_engine *eng = (pf_tls_engine *)lean_get_external_data(eng_obj);
  pthread_mutex_lock(&eng->mu);
  if (eng->closed || !eng->ssl) {
    pthread_mutex_unlock(&eng->mu);
    return lean_io_result_mk_ok(
      mk_pair(lean_box(2), mk_pair(lean_alloc_sarray(1, 0, 0), lean_box(0))));
  }
  int pending = SSL_pending(eng->ssl);
  uint32_t read_cap = pending > 16384 ? (uint32_t)pending : 16384U;
  if (max_bytes > read_cap) max_bytes = read_cap;
  lean_object *buf = lean_alloc_sarray(1, 0, max_bytes);
  ERR_clear_error();
  int n = SSL_read(eng->ssl, lean_sarray_cptr(buf), (int)max_bytes);
  int has_out = BIO_ctrl_pending(eng->wbio) > 0 ? 1 : 0;
  if (n > 0) {
    lean_sarray_set_size(buf, (size_t)n);
    pthread_mutex_unlock(&eng->mu);
    return lean_io_result_mk_ok(
      mk_pair(lean_box(0), mk_pair(buf, lean_box((size_t)has_out))));
  }
  int err = SSL_get_error(eng->ssl, n);
  pthread_mutex_unlock(&eng->mu);
  lean_dec_ref(buf);
  if (err == SSL_ERROR_WANT_READ || err == SSL_ERROR_WANT_WRITE) {
    return lean_io_result_mk_ok(
      mk_pair(lean_box(1), mk_pair(lean_alloc_sarray(1, 0, 0), lean_box((size_t)has_out))));
  }
  if (err == SSL_ERROR_ZERO_RETURN) {
    return lean_io_result_mk_ok(
      mk_pair(lean_box(2), mk_pair(lean_alloc_sarray(1, 0, 0), lean_box((size_t)has_out))));
  }
  if (err == SSL_ERROR_SYSCALL && ERR_peek_error() == 0) {
    return mk_io_err("TLS read failed: unexpected EOF without close_notify");
  }
  return mk_ssl_err("TLS read failed");
}

LEAN_EXPORT lean_obj_res polyfun_tls_engine_signal_eof(b_lean_obj_arg eng_obj,
                                                       lean_obj_arg world) {
  (void)world;
  pf_tls_engine *eng = (pf_tls_engine *)lean_get_external_data(eng_obj);
  pthread_mutex_lock(&eng->mu);
  if (!eng->closed && eng->rbio) {
    BIO_set_mem_eof_return(eng->rbio, 0);
  }
  pthread_mutex_unlock(&eng->mu);
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res polyfun_tls_engine_write(b_lean_obj_arg eng_obj,
                                                  b_lean_obj_arg data_obj,
                                                  lean_obj_arg world) {
  (void)world;
  pf_tls_engine *eng = (pf_tls_engine *)lean_get_external_data(eng_obj);
  const uint8_t *ptr = lean_sarray_cptr(data_obj);
  size_t remaining = lean_sarray_size(data_obj);
  pthread_mutex_lock(&eng->mu);
  if (eng->closed || !eng->ssl) {
    pthread_mutex_unlock(&eng->mu);
    return mk_io_err("TLS engine closed");
  }
  while (remaining > 0) {
    int chunk = remaining > (size_t)PF_TLS_MAX_IO_CHUNK
      ? (int)PF_TLS_MAX_IO_CHUNK : (int)remaining;
    ERR_clear_error();
    int written = SSL_write(eng->ssl, ptr, chunk);
    if (written <= 0) {
      lean_obj_res err = mk_ssl_err("TLS write failed");
      pthread_mutex_unlock(&eng->mu);
      return err;
    }
    ptr += written;
    remaining -= (size_t)written;
  }
  pthread_mutex_unlock(&eng->mu);
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res polyfun_tls_engine_drain_out(b_lean_obj_arg eng_obj,
                                                      lean_obj_arg world) {
  (void)world;
  pf_tls_engine *eng = (pf_tls_engine *)lean_get_external_data(eng_obj);
  pthread_mutex_lock(&eng->mu);
  if (!eng->ssl || !eng->wbio) {
    pthread_mutex_unlock(&eng->mu);
    return lean_io_result_mk_ok(lean_alloc_sarray(1, 0, 0));
  }
  size_t avail = BIO_ctrl_pending(eng->wbio);
  if (avail == 0) {
    pthread_mutex_unlock(&eng->mu);
    return lean_io_result_mk_ok(lean_alloc_sarray(1, 0, 0));
  }
  lean_object *buf = lean_alloc_sarray(1, 0, avail);
  size_t off = 0;
  while (off < avail) {
    size_t rem = avail - off;
    int to_read = rem > (size_t)PF_TLS_MAX_IO_CHUNK ? (int)PF_TLS_MAX_IO_CHUNK : (int)rem;
    int n = BIO_read(eng->wbio, lean_sarray_cptr(buf) + off, to_read);
    if (n <= 0) break;
    off += (size_t)n;
  }
  lean_sarray_set_size(buf, off);
  pthread_mutex_unlock(&eng->mu);
  return lean_io_result_mk_ok(buf);
}

LEAN_EXPORT lean_obj_res polyfun_tls_engine_shutdown(b_lean_obj_arg eng_obj,
                                                     lean_obj_arg world) {
  (void)world;
  pf_tls_engine *eng = (pf_tls_engine *)lean_get_external_data(eng_obj);
  pthread_mutex_lock(&eng->mu);
  if (eng->closed || !eng->ssl) {
    pthread_mutex_unlock(&eng->mu);
    return lean_io_result_mk_ok(lean_box(1));
  }
  ERR_clear_error();
  int rc = SSL_shutdown(eng->ssl);
  pthread_mutex_unlock(&eng->mu);
  return lean_io_result_mk_ok(lean_box(rc == 1 ? 1 : 0));
}

LEAN_EXPORT lean_obj_res polyfun_tls_engine_close(b_lean_obj_arg eng_obj,
                                                  lean_obj_arg world) {
  (void)world;
  pf_tls_engine *eng = (pf_tls_engine *)lean_get_external_data(eng_obj);
  pthread_mutex_lock(&eng->mu);
  eng->closed = 1;
  if (eng->ssl) {
    SSL_free(eng->ssl);
    eng->ssl = NULL;
    eng->rbio = NULL;
    eng->wbio = NULL;
  }
  pthread_mutex_unlock(&eng->mu);
  return lean_io_result_mk_ok(lean_box(0));
}
