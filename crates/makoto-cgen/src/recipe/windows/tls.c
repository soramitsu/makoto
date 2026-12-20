/* TLS 1.3 streams for the static Windows crypto provider. OpenSSL is
 * initialized without configuration by mk_crypto_init before program entry.
 * This unit uses the Windows SDK and /MT, never the freestanding headers. */
#define WIN32_LEAN_AND_MEAN
#include <winsock2.h>
#include <ws2tcpip.h>
#include <stdbool.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>
#include <openssl/err.h>
#include <openssl/ssl.h>
#include <openssl/pem.h>
#include <openssl/x509v3.h>
#include "tls.h"

struct mk_tls {
    SSL *ssl;
    bool broken;
    bool client_auth;
};

/* PEM chain, key and ALPN validation follow host_net.c. The statuses here
 * are the negative host ABI codes, independent of MSVC's errno values. */
/* PEM input never prompts: an encrypted key fails. */
static int no_password(char *buf, int size, int rwflag, void *u) {
    (void)buf; (void)size; (void)rwflag; (void)u;
    return -1;
}

/* The PEM reader stopped at the end of its input rather than at an error. */
static bool pem_at_end(void) {
    unsigned long last = ERR_peek_last_error();
    bool end = ERR_GET_LIB(last) == ERR_LIB_PEM && ERR_GET_REASON(last) == PEM_R_NO_START_LINE;
    ERR_clear_error();
    return end;
}

/* Trust exactly the certificates of `pem` (at least one). */
static int64_t load_roots(SSL_CTX *ctx, const uint8_t *pem, uint64_t len) {
    BIO *bio = BIO_new_mem_buf(pem, (int)len);
    if (!bio) return -12;
    X509_STORE *store = SSL_CTX_get_cert_store(ctx);
    int64_t err = 0;
    unsigned count = 0;
    X509 *cert;
    while (!err && (cert = PEM_read_bio_X509(bio, NULL, no_password, NULL))) {
        if (X509_STORE_add_cert(store, cert) != 1) err = -22;
        X509_free(cert);
        count++;
    }
    if (!err && (!pem_at_end() || count == 0)) err = -22;
    BIO_free(bio);
    return err;
}

/* The certificate chain (leaf first) and its private key. */
static int64_t load_identity(SSL_CTX *ctx, const uint8_t *cert_pem, uint64_t cert_len,
                             const uint8_t *key_pem, uint64_t key_len) {
    BIO *certs = BIO_new_mem_buf(cert_pem, (int)cert_len);
    BIO *keys = BIO_new_mem_buf(key_pem, (int)key_len);
    int64_t err = certs && keys ? 0 : -12;
    X509 *cert = err ? NULL : PEM_read_bio_X509(certs, NULL, no_password, NULL);
    if (!err && (!cert || SSL_CTX_use_certificate(ctx, cert) != 1)) err = -22;
    X509_free(cert);
    while (!err && (cert = PEM_read_bio_X509(certs, NULL, no_password, NULL))) {
        if (SSL_CTX_add0_chain_cert(ctx, cert) != 1) {
            X509_free(cert);
            err = -22;
        }
    }
    if (!err && !pem_at_end()) err = -22;
    EVP_PKEY *key = err ? NULL : PEM_read_bio_PrivateKey(keys, NULL, no_password, NULL);
    if (!err && (!key || SSL_CTX_use_PrivateKey(ctx, key) != 1 || SSL_CTX_check_private_key(ctx) != 1))
        err = -22;
    EVP_PKEY_free(key);
    BIO_free(certs);
    BIO_free(keys);
    ERR_clear_error();
    return err;
}

/* An ALPN wire-format list: entries of one length byte (1..255) and that many bytes. */
static bool alpn_list_ok(const uint8_t *p, uint64_t len) {
    if (len > 65535) return false;
    for (uint64_t i = 0; i < len; i += 1 + (uint64_t)p[i])
        if (p[i] == 0 || p[i] > len - i - 1) return false;
    return true;
}

static bool alpn_offered(const uint8_t *list, uint64_t len, const unsigned char *p, unsigned n) {
    for (uint64_t i = 0; i < len; i += 1 + (uint64_t)list[i])
        if (list[i] == n && !memcmp(list + i + 1, p, n)) return true;
    return false;
}

/* Select in server preference order. Never use the fallback returned by
 * SSL_select_next_proto when the two protocol lists do not overlap. */
struct server_protocols { const uint8_t *data; unsigned len; };
static int select_protocol(SSL *ssl, const unsigned char **out, unsigned char *len,
                           const unsigned char *in, unsigned size, void *unused) {
    (void)unused;
    const struct server_protocols *p = SSL_get_app_data(ssl);
    unsigned char *choice = NULL;
    if (!p || SSL_select_next_proto(&choice, len, p->data, p->len, in, size) != OPENSSL_NPN_NEGOTIATED)
        return SSL_TLSEXT_ERR_ALERT_FATAL;
    *out = choice;
    return SSL_TLSEXT_ERR_OK;
}

/* An explicit file or directory never widens trust to the Windows ROOT
 * store. Its URI opts in to OpenSSL's read-only Windows store loader. */
static int default_roots(SSL_CTX *ctx) {
    char *file = NULL, *dir = NULL;
    if (_dupenv_s(&file, NULL, "SSL_CERT_FILE") || _dupenv_s(&dir, NULL, "SSL_CERT_DIR")) {
        free(file);
        free(dir);
        return -12;
    }
    int ok;
    if (file && strcmp(file, "org.openssl.winstore:") == 0) {
        ok = SSL_CTX_load_verify_store(ctx, file);
    } else if (file || dir) {
        ok = SSL_CTX_load_verify_locations(ctx, file, dir);
    } else {
        ok = SSL_CTX_set_default_verify_paths(ctx);
    }
    free(file);
    free(dir);
    return ok == 1 ? 0 : -71;
}

static int configure(SSL_CTX *ctx, enum mk_tls_mode mode, const uint8_t *ca, uint64_t ca_len,
                     const uint8_t *cert, uint64_t cert_len, const uint8_t *key, uint64_t key_len) {
    SSL_CTX_set_mode(ctx, SSL_MODE_ENABLE_PARTIAL_WRITE | SSL_MODE_ACCEPT_MOVING_WRITE_BUFFER);
    if (SSL_CTX_set_min_proto_version(ctx, TLS1_3_VERSION) != 1 ||
        SSL_CTX_set_max_proto_version(ctx, TLS1_3_VERSION) != 1) return -71;
    if (mode == MK_TLS_CONNECT) return 0;
    int err = 0;
    if (mode != MK_TLS_SERVER || ca_len) {
        SSL_CTX_set_verify(ctx, SSL_VERIFY_PEER |
            (mode == MK_TLS_SERVER ? SSL_VERIFY_FAIL_IF_NO_PEER_CERT : 0), NULL);
        err = ca_len ? (int)load_roots(ctx, ca, ca_len) : default_roots(ctx);
    }
    if (!err && cert_len) err = (int)load_identity(ctx, cert, cert_len, key, key_len);
    return err;
}

int64_t mk_tls_prepare(mk_tls **result, uintptr_t fd, enum mk_tls_mode mode,
                       const uint8_t *host, uint64_t n, const uint8_t *ca, uint64_t ca_len,
                       const uint8_t *cert, uint64_t cert_len, const uint8_t *key, uint64_t key_len,
                       const uint8_t *alpn, uint64_t alpn_len) {
    char name[1025];
    const bool server = mode == MK_TLS_SERVER;
    if (n >= sizeof name) return -36;
    if ((server ? !cert_len : (!host || !n || memchr(host, 0, n))) || (alpn_len && !alpn) ||
        ca_len > INT_MAX || cert_len > INT_MAX || key_len > INT_MAX ||
        (ca_len && !ca) || (cert_len && !cert) || (key_len && !key) ||
        (cert_len == 0) != (key_len == 0)) return -22;
    /* OpenSSL's Windows socket BIO takes int. Never truncate a handle. */
    if (fd > INT_MAX) return -9;
    if (!server) {
        memcpy(name, host, n);
        name[n] = 0;
    }
    unsigned char single[256];
    if (mode == MK_TLS_CLIENT || server) {
        if (!alpn_list_ok(alpn, alpn_len)) return -22;
    } else {
        if (!alpn_len || alpn_len > 255) return -22;
        single[0] = (unsigned char)alpn_len;
        memcpy(single + 1, alpn, alpn_len);
        alpn = single;
        ++alpn_len;
    }

    ERR_clear_error();
    SSL_CTX *ctx = SSL_CTX_new(server ? TLS_server_method() : TLS_client_method());
    if (!ctx) return -12;
    int err = configure(ctx, mode, ca, ca_len, cert, cert_len, key, key_len);
    if (server && alpn_len) SSL_CTX_set_alpn_select_cb(ctx, select_protocol, NULL);
    SSL *ssl = err ? NULL : SSL_new(ctx);
    SSL_CTX_free(ctx);
    if (!ssl) return err ? err : -12;
    if (!server) {
        bool verify = mode != MK_TLS_CONNECT;
        unsigned char ip[16];
        bool literal = InetPtonA(AF_INET, name, ip) == 1 || InetPtonA(AF_INET6, name, ip) == 1;
        // Never the subject CN, never a partial wildcard (D-209), as in host_net.c.
        if (verify)
            SSL_set_hostflags(ssl, X509_CHECK_FLAG_NEVER_CHECK_SUBJECT | X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS);
        if (verify && (literal ? X509_VERIFY_PARAM_set1_ip_asc(SSL_get0_param(ssl), name)
                               : SSL_set1_host(ssl, name)) != 1) err = -22;
        if (!err && (!verify || !literal) && SSL_set_tlsext_host_name(ssl, name) != 1) err = -22;
        if (!err && alpn_len && SSL_set_alpn_protos(ssl, alpn, (unsigned)alpn_len) != 0) err = -12;
    }
    if (!err && SSL_set_fd(ssl, (int)fd) != 1) err = -12;
    mk_tls *s = err ? NULL : calloc(1, sizeof *s);
    if (!s) { SSL_free(ssl); return err ? err : -12; }
    s->ssl = ssl;
    s->client_auth = server && ca_len != 0;
    s->broken = true; /* no shutdown on a failed handshake */
    *result = s;
    return 0;
}

static int64_t negotiate(SSL *ssl, struct slot *owner, bool server, uint64_t deadline) {
    for (;;) {
        ERR_clear_error();
        int rc = server ? SSL_accept(ssl) : SSL_connect(ssl);
        if (rc == 1) return 0;
        int code = SSL_get_error(ssl, rc);
        if (code != SSL_ERROR_WANT_READ && code != SSL_ERROR_WANT_WRITE) return -71;
        int64_t err = mk_tls_wait(owner, code == SSL_ERROR_WANT_WRITE, deadline);
        if (err) return err;
    }
}

int64_t mk_tls_handshake(mk_tls *s, struct slot *owner, enum mk_tls_mode mode,
                         const uint8_t *alpn, uint64_t alpn_len, uint64_t deadline) {
    SSL *ssl = s->ssl;
    const bool server = mode == MK_TLS_SERVER;
    struct server_protocols protocols = { alpn, (unsigned)alpn_len };
    if (server && !SSL_set_app_data(ssl, &protocols)) return -12;
    int64_t status = negotiate(ssl, owner, server, deadline);
    if (server) SSL_set_app_data(ssl, NULL);
    if (status) return status;
    const unsigned char *selected = NULL;
    unsigned len = 0;
    SSL_get0_alpn_selected(ssl, &selected, &len);
    bool matched = len && ((mode == MK_TLS_CLIENT || server)
        ? alpn_offered(alpn, alpn_len, selected, len)
        : len == alpn_len && !memcmp(selected, alpn, len));
    if (!mk_tls_admit(mode, s->client_auth, SSL_get0_peer_certificate(ssl) != NULL,
                      SSL_get_verify_result(ssl) == X509_V_OK, alpn_len != 0, len != 0, matched))
        return -71;
    s->broken = false;
    return 0;
}

int64_t mk_tls_io(mk_tls *s, struct slot *owner, const uint8_t *in, uint8_t *out,
                  uint64_t n, uint64_t deadline) {
    if (s->broken) return -32;
    for (;;) {
        size_t count = 0;
        ERR_clear_error();
        int rc = in ? SSL_write_ex(s->ssl, in, n, &count) : SSL_read_ex(s->ssl, out, n, &count);
        if (rc == 1) return (int64_t)count;
        int code = SSL_get_error(s->ssl, rc);
        if (code == SSL_ERROR_ZERO_RETURN) return in ? -32 : 0;
        if (code != SSL_ERROR_WANT_READ && code != SSL_ERROR_WANT_WRITE) {
            s->broken = true;
            return -71;
        }
        int64_t err = mk_tls_wait(owner, code == SSL_ERROR_WANT_WRITE, deadline);
        if (!err) continue;
        /* An interrupted record cannot be retried with different bytes. */
        if (in) s->broken = true;
        return err;
    }
}

int64_t mk_tls_info(mk_tls *s, uint8_t *out, uint64_t cap, int der) {
    if (cap && !out) return -22;
    if (der) {
        X509 *leaf = SSL_get0_peer_certificate(s->ssl);
        int len = leaf ? i2d_X509(leaf, NULL) : -1;
        if (len <= 0) return -71;
        if ((uint64_t)len > cap) return -105;
        return i2d_X509(leaf, &out) == len ? len : -71;
    }
    const unsigned char *selected = NULL;
    unsigned len = 0;
    SSL_get0_alpn_selected(s->ssl, &selected, &len);
    if (len > cap) return -105;
    if (len) memcpy(out, selected, len);
    return len;
}

void mk_tls_shutdown(mk_tls *s) {
    if (s->broken || (SSL_get_shutdown(s->ssl) & SSL_SENT_SHUTDOWN)) return;
    ERR_clear_error();
    (void)SSL_shutdown(s->ssl); /* nonblocking close_notify, never wait for peer */
    ERR_clear_error();
}

void mk_tls_free(mk_tls *s) {
    if (!s) return;
    mk_tls_shutdown(s);
    SSL_free(s->ssl);
    free(s);
    ERR_clear_error();
}
