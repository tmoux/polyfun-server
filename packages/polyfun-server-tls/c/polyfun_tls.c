#include <lean/lean.h>

#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <netinet/in.h>
#include <poll.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <unistd.h>

#include <openssl/err.h>
#include <openssl/ssl.h>
#include <openssl/x509v3.h>

#define PF_TLS_MAX_IO_CHUNK 0x40000000U

typedef struct {
  SSL_CTX *ctx;
} pf_tls_server_ctx;

typedef struct {
  pthread_mutex_t mu;
  int fd;
  int wake_r;
  int wake_w;
} pf_tls_listener;

typedef struct {
  pthread_mutex_t mu;
  SSL *ssl;
  int fd;
  int is_server;
} pf_tls_conn;

static lean_external_class *g_server_ctx_class = NULL;
static lean_external_class *g_listener_class = NULL;
static lean_external_class *g_conn_class = NULL;
static pthread_once_t g_init_once = PTHREAD_ONCE_INIT;

static int has_embedded_nul(b_lean_obj_arg s) {
  size_t len = lean_string_size(s);
  if (len == 0) return 0;
  return strlen(lean_string_cstr(s)) != (len - 1);
}

static lean_obj_res mk_io_err(const char *msg) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

static lean_obj_res mk_ssl_err(const char *prefix) {
  unsigned long code = ERR_get_error();
  char detail[256];
  if (code != 0) {
    ERR_error_string_n(code, detail, sizeof(detail));
  } else if (errno != 0) {
    snprintf(detail, sizeof(detail), "%s", strerror(errno));
  } else {
    snprintf(detail, sizeof(detail), "unknown OpenSSL error");
  }
  ERR_clear_error();
  char buf[384];
  snprintf(buf, sizeof(buf), "%s: %s", prefix, detail);
  return mk_io_err(buf);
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

static void listener_finalize(void *ptr) {
  pf_tls_listener *l = (pf_tls_listener *)ptr;
  if (l) {
    if (l->fd >= 0) close(l->fd);
    if (l->wake_r >= 0) close(l->wake_r);
    if (l->wake_w >= 0) close(l->wake_w);
    pthread_mutex_destroy(&l->mu);
    free(l);
  }
}

static void conn_close_locked(pf_tls_conn *c, int do_shutdown) {
  if (c->ssl) {
    if (do_shutdown) {
      ERR_clear_error();
      errno = 0;
      (void)SSL_shutdown(c->ssl);
    }
    SSL_free(c->ssl);
    c->ssl = NULL;
  }
  if (c->fd >= 0) {
    close(c->fd);
    c->fd = -1;
  }
}

/* Finalizer never calls blocking SSL_shutdown so GC cannot stall on SO_SNDTIMEO. */
static void conn_finalize(void *ptr) {
  pf_tls_conn *c = (pf_tls_conn *)ptr;
  if (c) {
    pthread_mutex_lock(&c->mu);
    conn_close_locked(c, 0);
    pthread_mutex_unlock(&c->mu);
    pthread_mutex_destroy(&c->mu);
    free(c);
  }
}

static void ensure_classes_impl(void) {
  g_server_ctx_class = lean_register_external_class(server_ctx_finalize, noop_foreach);
  g_listener_class = lean_register_external_class(listener_finalize, noop_foreach);
  g_conn_class = lean_register_external_class(conn_finalize, noop_foreach);
}

static void ensure_classes(void) {
  pthread_once(&g_init_once, ensure_classes_impl);
}

static void set_sock_timeout(int fd, uint32_t timeout_ms) {
  if (timeout_ms == 0) return;
  struct timeval tv;
  tv.tv_sec = timeout_ms / 1000;
  tv.tv_usec = (suseconds_t)((timeout_ms % 1000) * 1000);
  (void)setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
  (void)setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv));
}

static void format_peer_addr(const struct sockaddr_storage *addr, char *out, size_t out_len) {
  char host[INET6_ADDRSTRLEN];
  if (addr->ss_family == AF_INET) {
    const struct sockaddr_in *a = (const struct sockaddr_in *)addr;
    if (inet_ntop(AF_INET, &a->sin_addr, host, sizeof(host)) != NULL) {
      snprintf(out, out_len, "%s:%u", host, (unsigned)ntohs(a->sin_port));
      return;
    }
  } else if (addr->ss_family == AF_INET6) {
    const struct sockaddr_in6 *a = (const struct sockaddr_in6 *)addr;
    if (inet_ntop(AF_INET6, &a->sin6_addr, host, sizeof(host)) != NULL) {
      snprintf(out, out_len, "[%s]:%u", host, (unsigned)ntohs(a->sin6_port));
      return;
    }
  }
  snprintf(out, out_len, "unknown");
}

/* Strip a single matching pair of `[` `]` around an IPv6 literal into `out`. */
static const char *strip_brackets(const char *s, char *out, size_t out_len) {
  size_t n = strlen(s);
  if (n >= 2 && s[0] == '[' && s[n - 1] == ']' && (n - 2) < out_len) {
    memcpy(out, s + 1, n - 2);
    out[n - 2] = '\0';
    return out;
  }
  return s;
}

static int connect_with_timeout(int fd, const struct sockaddr *addr, socklen_t len,
                                uint32_t timeout_ms) {
  if (timeout_ms == 0) {
    int rc;
    do {
      rc = connect(fd, addr, len);
    } while (rc < 0 && errno == EINTR);
    return rc;
  }
  int flags = fcntl(fd, F_GETFL, 0);
  if (flags < 0 || fcntl(fd, F_SETFL, flags | O_NONBLOCK) < 0) return -1;
  int rc = connect(fd, addr, len);
  if (rc < 0 && errno != EINPROGRESS) {
    (void)fcntl(fd, F_SETFL, flags);
    return -1;
  }
  if (rc < 0) {
    struct pollfd pfd = { .fd = fd, .events = POLLOUT, .revents = 0 };
    int prc;
    do {
      prc = poll(&pfd, 1, (int)(timeout_ms > 0x7fffffffU ? 0x7fffffffU : timeout_ms));
    } while (prc < 0 && errno == EINTR);
    if (prc <= 0) {
      if (prc == 0) errno = ETIMEDOUT;
      (void)fcntl(fd, F_SETFL, flags);
      return -1;
    }
    int so_err = 0;
    socklen_t slen = sizeof(so_err);
    if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &so_err, &slen) < 0 || so_err != 0) {
      errno = so_err != 0 ? so_err : errno;
      (void)fcntl(fd, F_SETFL, flags);
      return -1;
    }
  }
  (void)fcntl(fd, F_SETFL, flags);
  set_sock_timeout(fd, timeout_ms);
  return 0;
}

LEAN_EXPORT lean_obj_res polyfun_tls_server_ctx_new(b_lean_obj_arg cert_pem,
                                                    b_lean_obj_arg key_pem,
                                                    lean_obj_arg world) {
  (void)world;
  ensure_classes();
  if (has_embedded_nul(cert_pem) || has_embedded_nul(key_pem)) {
    return mk_io_err("certificate or key path contains embedded NUL byte");
  }
  const char *cert_path = lean_string_cstr(cert_pem);
  const char *key_path = lean_string_cstr(key_pem);
  ERR_clear_error();
  SSL_CTX *ctx = SSL_CTX_new(TLS_server_method());
  if (!ctx) return mk_ssl_err("SSL_CTX_new failed");
  if (SSL_CTX_set_min_proto_version(ctx, TLS1_2_VERSION) != 1) {
    SSL_CTX_free(ctx);
    return mk_ssl_err("SSL_CTX_set_min_proto_version failed");
  }
  if (SSL_CTX_use_certificate_chain_file(ctx, cert_path) != 1) {
    SSL_CTX_free(ctx);
    return mk_ssl_err("failed to load certificate chain");
  }
  if (SSL_CTX_use_PrivateKey_file(ctx, key_path, SSL_FILETYPE_PEM) != 1) {
    SSL_CTX_free(ctx);
    return mk_ssl_err("failed to load private key");
  }
  if (SSL_CTX_check_private_key(ctx) != 1) {
    SSL_CTX_free(ctx);
    return mk_ssl_err("private key does not match certificate");
  }
  pf_tls_server_ctx *wrap = (pf_tls_server_ctx *)calloc(1, sizeof(*wrap));
  if (!wrap) {
    SSL_CTX_free(ctx);
    return mk_io_err("out of memory");
  }
  wrap->ctx = ctx;
  return lean_io_result_mk_ok(lean_alloc_external(g_server_ctx_class, wrap));
}

LEAN_EXPORT lean_obj_res polyfun_tls_listener_bind(b_lean_obj_arg host_obj,
                                                   uint16_t port,
                                                   uint32_t backlog,
                                                   lean_obj_arg world) {
  (void)world;
  ensure_classes();
  if (has_embedded_nul(host_obj)) {
    return mk_io_err("bind host contains embedded NUL byte");
  }
  const char *raw_host = lean_string_cstr(host_obj);
  char host_buf[256];
  const char *host = raw_host[0] == '\0' ? NULL : strip_brackets(raw_host, host_buf, sizeof(host_buf));
  char port_str[16];
  snprintf(port_str, sizeof(port_str), "%u", (unsigned)port);

  struct addrinfo hints;
  memset(&hints, 0, sizeof(hints));
  hints.ai_family = AF_UNSPEC;
  hints.ai_socktype = SOCK_STREAM;
  hints.ai_flags = AI_PASSIVE;

  struct addrinfo *res = NULL;
  int gai = getaddrinfo(host, port_str, &hints, &res);
  if (gai != 0) {
    char buf[256];
    snprintf(buf, sizeof(buf), "getaddrinfo failed: %s", gai_strerror(gai));
    return mk_io_err(buf);
  }

  int fd = -1;
  for (struct addrinfo *p = res; p != NULL; p = p->ai_next) {
    fd = socket(p->ai_family, p->ai_socktype, p->ai_protocol);
    if (fd < 0) continue;
    int one = 1;
    (void)setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
    if (bind(fd, p->ai_addr, p->ai_addrlen) == 0 && listen(fd, (int)backlog) == 0) {
      break;
    }
    close(fd);
    fd = -1;
  }
  freeaddrinfo(res);
  if (fd < 0) {
    return mk_io_err("failed to bind/listen TLS socket");
  }

  int wake_fds[2] = { -1, -1 };
  if (pipe(wake_fds) != 0) {
    close(fd);
    return mk_io_err("failed to create listener wake pipe");
  }
  (void)fcntl(wake_fds[0], F_SETFL, O_NONBLOCK);
  (void)fcntl(wake_fds[1], F_SETFL, O_NONBLOCK);

  struct sockaddr_storage bound;
  socklen_t blen = sizeof(bound);
  uint16_t actual_port = port;
  if (getsockname(fd, (struct sockaddr *)&bound, &blen) == 0) {
    if (bound.ss_family == AF_INET) {
      actual_port = ntohs(((struct sockaddr_in *)&bound)->sin_port);
    } else if (bound.ss_family == AF_INET6) {
      actual_port = ntohs(((struct sockaddr_in6 *)&bound)->sin6_port);
    }
  }

  pf_tls_listener *l = (pf_tls_listener *)calloc(1, sizeof(*l));
  if (!l) {
    close(fd);
    close(wake_fds[0]);
    close(wake_fds[1]);
    return mk_io_err("out of memory");
  }
  if (pthread_mutex_init(&l->mu, NULL) != 0) {
    close(fd);
    close(wake_fds[0]);
    close(wake_fds[1]);
    free(l);
    return mk_io_err("failed to initialize listener mutex");
  }
  l->fd = fd;
  l->wake_r = wake_fds[0];
  l->wake_w = wake_fds[1];

  lean_object *pair = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(pair, 0, lean_alloc_external(g_listener_class, l));
  lean_ctor_set(pair, 1, lean_box(actual_port));
  return lean_io_result_mk_ok(pair);
}

/* Accept TCP socket without performing blocking SSL_accept on the accept loop thread. */
LEAN_EXPORT lean_obj_res polyfun_tls_listener_accept(b_lean_obj_arg listener_obj,
                                                     b_lean_obj_arg ctx_obj,
                                                     uint32_t io_timeout_ms,
                                                     lean_obj_arg world) {
  (void)world;
  pf_tls_listener *l = (pf_tls_listener *)lean_get_external_data(listener_obj);
  pf_tls_server_ctx *sctx = (pf_tls_server_ctx *)lean_get_external_data(ctx_obj);

  pthread_mutex_lock(&l->mu);
  int lfd = l->fd;
  int wfd = l->wake_r;
  pthread_mutex_unlock(&l->mu);
  if (lfd < 0 || wfd < 0) return mk_io_err("TLS listener closed");

  struct pollfd pfds[2] = {
    { .fd = lfd, .events = POLLIN, .revents = 0 },
    { .fd = wfd, .events = POLLIN, .revents = 0 }
  };
  int prc;
  do {
    prc = poll(pfds, 2, -1);
  } while (prc < 0 && errno == EINTR);
  if (prc < 0) return mk_io_err(strerror(errno));
  if (pfds[1].revents & (POLLIN | POLLHUP | POLLERR)) {
    return mk_io_err("TLS listener closed");
  }

  struct sockaddr_storage peer;
  socklen_t plen = sizeof(peer);
  pthread_mutex_lock(&l->mu);
  if (l->fd < 0) {
    pthread_mutex_unlock(&l->mu);
    return mk_io_err("TLS listener closed");
  }
  int cfd = accept(l->fd, (struct sockaddr *)&peer, &plen);
  pthread_mutex_unlock(&l->mu);
  if (cfd < 0) {
    return mk_io_err(errno == EBADF || errno == EINVAL ? "TLS listener closed" : strerror(errno));
  }
  set_sock_timeout(cfd, io_timeout_ms);

  ERR_clear_error();
  SSL *ssl = SSL_new(sctx->ctx);
  if (!ssl) {
    close(cfd);
    return mk_ssl_err("SSL_new failed");
  }
  SSL_set_fd(ssl, cfd);

  pf_tls_conn *c = (pf_tls_conn *)calloc(1, sizeof(*c));
  if (!c) {
    SSL_free(ssl);
    close(cfd);
    return mk_io_err("out of memory");
  }
  if (pthread_mutex_init(&c->mu, NULL) != 0) {
    SSL_free(ssl);
    close(cfd);
    free(c);
    return mk_io_err("failed to initialize connection mutex");
  }
  c->ssl = ssl;
  c->fd = cfd;
  c->is_server = 1;

  char peer_str[128];
  format_peer_addr(&peer, peer_str, sizeof(peer_str));

  lean_object *pair = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(pair, 0, lean_alloc_external(g_conn_class, c));
  lean_ctor_set(pair, 1, lean_mk_string(peer_str));
  return lean_io_result_mk_ok(pair);
}

LEAN_EXPORT lean_obj_res polyfun_tls_conn_handshake(b_lean_obj_arg conn_obj,
                                                    lean_obj_arg world) {
  (void)world;
  pf_tls_conn *c = (pf_tls_conn *)lean_get_external_data(conn_obj);
  pthread_mutex_lock(&c->mu);
  if (!c->ssl) {
    pthread_mutex_unlock(&c->mu);
    return mk_io_err("TLS connection closed");
  }
  ERR_clear_error();
  errno = 0;
  int rc = c->is_server ? SSL_accept(c->ssl) : SSL_connect(c->ssl);
  if (rc != 1) {
    pthread_mutex_unlock(&c->mu);
    return mk_ssl_err("TLS handshake (server) failed");
  }
  pthread_mutex_unlock(&c->mu);
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res polyfun_tls_listener_close(b_lean_obj_arg listener_obj,
                                                    lean_obj_arg world) {
  (void)world;
  pf_tls_listener *l = (pf_tls_listener *)lean_get_external_data(listener_obj);
  pthread_mutex_lock(&l->mu);
  if (l->wake_w >= 0) {
    char b = 1;
    ssize_t unused = write(l->wake_w, &b, 1);
    (void)unused;
    close(l->wake_w);
    l->wake_w = -1;
  }
  if (l->fd >= 0) {
    shutdown(l->fd, SHUT_RDWR);
    close(l->fd);
    l->fd = -1;
  }
  pthread_mutex_unlock(&l->mu);
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res polyfun_tls_client_connect(b_lean_obj_arg host_obj,
                                                    uint16_t port,
                                                    b_lean_obj_arg sni_obj,
                                                    b_lean_obj_arg ca_opt_obj,
                                                    uint8_t insecure_skip_verify,
                                                    uint32_t timeout_ms,
                                                    lean_obj_arg world) {
  (void)world;
  ensure_classes();
  if (has_embedded_nul(host_obj) || has_embedded_nul(sni_obj)) {
    return mk_io_err("host or serverName contains embedded NUL byte");
  }
  if (!lean_is_scalar(ca_opt_obj) && has_embedded_nul(lean_ctor_get(ca_opt_obj, 0))) {
    return mk_io_err("caCertPath contains embedded NUL byte");
  }
  const char *raw_host = lean_string_cstr(host_obj);
  const char *raw_sni = lean_string_cstr(sni_obj);
  if (!insecure_skip_verify && raw_sni[0] == '\0') {
    return mk_io_err("serverName must be non-empty when TLS verification is enabled");
  }
  char host_buf[256];
  char sni_buf[256];
  const char *host = strip_brackets(raw_host, host_buf, sizeof(host_buf));
  const char *sni = strip_brackets(raw_sni, sni_buf, sizeof(sni_buf));
  char port_str[16];
  snprintf(port_str, sizeof(port_str), "%u", (unsigned)port);

  struct addrinfo hints;
  memset(&hints, 0, sizeof(hints));
  hints.ai_family = AF_UNSPEC;
  hints.ai_socktype = SOCK_STREAM;

  struct addrinfo *res = NULL;
  int gai = getaddrinfo(host, port_str, &hints, &res);
  if (gai != 0) {
    char buf[256];
    snprintf(buf, sizeof(buf), "getaddrinfo failed: %s", gai_strerror(gai));
    return mk_io_err(buf);
  }

  int fd = -1;
  for (struct addrinfo *p = res; p != NULL; p = p->ai_next) {
    fd = socket(p->ai_family, p->ai_socktype, p->ai_protocol);
    if (fd < 0) continue;
    if (connect_with_timeout(fd, p->ai_addr, p->ai_addrlen, timeout_ms) == 0) {
      break;
    }
    close(fd);
    fd = -1;
  }
  freeaddrinfo(res);
  if (fd < 0) {
    return mk_io_err("failed to connect TCP socket for TLS");
  }

  ERR_clear_error();
  SSL_CTX *ctx = SSL_CTX_new(TLS_client_method());
  if (!ctx) {
    close(fd);
    return mk_ssl_err("SSL_CTX_new (client) failed");
  }
  if (SSL_CTX_set_min_proto_version(ctx, TLS1_2_VERSION) != 1) {
    SSL_CTX_free(ctx);
    close(fd);
    return mk_ssl_err("SSL_CTX_set_min_proto_version failed");
  }

  if (insecure_skip_verify) {
    SSL_CTX_set_verify(ctx, SSL_VERIFY_NONE, NULL);
  } else {
    SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER, NULL);
    if (!lean_is_scalar(ca_opt_obj)) {
      const char *ca_path = lean_string_cstr(lean_ctor_get(ca_opt_obj, 0));
      if (SSL_CTX_load_verify_locations(ctx, ca_path, NULL) != 1) {
        SSL_CTX_free(ctx);
        close(fd);
        return mk_ssl_err("failed to load CA certificate file");
      }
    } else if (SSL_CTX_set_default_verify_paths(ctx) != 1) {
      SSL_CTX_free(ctx);
      close(fd);
      return mk_ssl_err("failed to load default CA trust store");
    }
  }

  SSL *ssl = SSL_new(ctx);
  SSL_CTX_free(ctx);
  if (!ssl) {
    close(fd);
    return mk_ssl_err("SSL_new (client) failed");
  }
  SSL_set_fd(ssl, fd);

  if (sni[0] != '\0') {
    struct in_addr v4;
    struct in6_addr v6;
    int is_ip = (inet_pton(AF_INET, sni, &v4) == 1) || (inet_pton(AF_INET6, sni, &v6) == 1);
    if (!is_ip && SSL_set_tlsext_host_name(ssl, sni) != 1) {
      SSL_free(ssl);
      close(fd);
      return mk_ssl_err("failed to set TLS SNI server name");
    }
    if (!insecure_skip_verify) {
      X509_VERIFY_PARAM *param = SSL_get0_param(ssl);
      int ok = is_ip ? X509_VERIFY_PARAM_set1_ip_asc(param, sni)
                     : X509_VERIFY_PARAM_set1_host(param, sni, 0);
      if (ok != 1) {
        SSL_free(ssl);
        close(fd);
        return mk_ssl_err("failed to configure TLS peer identity verification");
      }
    }
  }

  ERR_clear_error();
  errno = 0;
  if (SSL_connect(ssl) != 1) {
    long vres = SSL_get_verify_result(ssl);
    SSL_free(ssl);
    close(fd);
    if (vres != X509_V_OK) {
      ERR_clear_error();
      char buf[256];
      snprintf(buf, sizeof(buf), "TLS certificate verification failed: %s",
               X509_verify_cert_error_string(vres));
      return mk_io_err(buf);
    }
    return mk_ssl_err("TLS handshake (client) failed");
  }

  pf_tls_conn *c = (pf_tls_conn *)calloc(1, sizeof(*c));
  if (!c) {
    SSL_free(ssl);
    close(fd);
    return mk_io_err("out of memory");
  }
  if (pthread_mutex_init(&c->mu, NULL) != 0) {
    SSL_free(ssl);
    close(fd);
    free(c);
    return mk_io_err("failed to initialize connection mutex");
  }
  c->ssl = ssl;
  c->fd = fd;
  c->is_server = 0;
  return lean_io_result_mk_ok(lean_alloc_external(g_conn_class, c));
}

LEAN_EXPORT lean_obj_res polyfun_tls_read(b_lean_obj_arg conn_obj,
                                          uint32_t max_bytes,
                                          lean_obj_arg world) {
  (void)world;
  if (max_bytes == 0) {
    return lean_io_result_mk_ok(lean_alloc_sarray(1, 0, 0));
  }
  if (max_bytes > PF_TLS_MAX_IO_CHUNK) {
    max_bytes = PF_TLS_MAX_IO_CHUNK;
  }
  pf_tls_conn *c = (pf_tls_conn *)lean_get_external_data(conn_obj);
  pthread_mutex_lock(&c->mu);
  SSL *ssl = c->ssl;
  if (!ssl) {
    pthread_mutex_unlock(&c->mu);
    return lean_io_result_mk_ok(lean_alloc_sarray(1, 0, 0));
  }
  lean_object *buf = lean_alloc_sarray(1, 0, max_bytes);
  int n;
  int err = SSL_ERROR_NONE;
  for (;;) {
    ERR_clear_error();
    errno = 0;
    n = SSL_read(ssl, lean_sarray_cptr(buf), (int)max_bytes);
    if (n > 0) {
      lean_sarray_set_size(buf, (size_t)n);
      pthread_mutex_unlock(&c->mu);
      return lean_io_result_mk_ok(buf);
    }
    err = SSL_get_error(ssl, n);
    if (err == SSL_ERROR_SYSCALL && errno == EINTR) continue;
    break;
  }
  pthread_mutex_unlock(&c->mu);
  lean_dec_ref(buf);
  if (err == SSL_ERROR_ZERO_RETURN || (err == SSL_ERROR_SYSCALL && errno == 0)) {
    return lean_io_result_mk_ok(lean_alloc_sarray(1, 0, 0));
  }
  return mk_ssl_err("SSL_read failed");
}

LEAN_EXPORT lean_obj_res polyfun_tls_write_all(b_lean_obj_arg conn_obj,
                                               b_lean_obj_arg data_obj,
                                               lean_obj_arg world) {
  (void)world;
  pf_tls_conn *c = (pf_tls_conn *)lean_get_external_data(conn_obj);
  const uint8_t *ptr = lean_sarray_cptr(data_obj);
  size_t remaining = lean_sarray_size(data_obj);
  pthread_mutex_lock(&c->mu);
  if (!c->ssl) {
    pthread_mutex_unlock(&c->mu);
    return mk_io_err("TLS connection closed");
  }
  while (remaining > 0) {
    int chunk = remaining > (size_t)PF_TLS_MAX_IO_CHUNK ? (int)PF_TLS_MAX_IO_CHUNK : (int)remaining;
    ERR_clear_error();
    errno = 0;
    int written = SSL_write(c->ssl, ptr, chunk);
    if (written <= 0) {
      int err = SSL_get_error(c->ssl, written);
      if (err == SSL_ERROR_SYSCALL && errno == EINTR) continue;
      pthread_mutex_unlock(&c->mu);
      return mk_ssl_err("SSL_write failed");
    }
    ptr += written;
    remaining -= (size_t)written;
  }
  pthread_mutex_unlock(&c->mu);
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res polyfun_tls_close(b_lean_obj_arg conn_obj, lean_obj_arg world) {
  (void)world;
  pf_tls_conn *c = (pf_tls_conn *)lean_get_external_data(conn_obj);
  pthread_mutex_lock(&c->mu);
  conn_close_locked(c, 1);
  pthread_mutex_unlock(&c->mu);
  return lean_io_result_mk_ok(lean_box(0));
}
