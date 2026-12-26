/* Link this probe to the exact /3 tls.obj. Only OpenSSL responses and the
 * scheduler wait are supplied by the test. No real sockets or keys here. */
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <openssl/ssl.h>
#include <openssl/err.h>
#include <openssl/x509v3.h>
#include "tls.h"
#include "probe_layout.h"

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "TLS probe failed at line %d\n", __LINE__); exit(1); } } while (0)
#define DEADLINE UINT64_C(0x1020304050607080)

static struct slot { int marker; } owner;
static char connection, certificate;
static SSL *const channel = (SSL *)&connection;
static const unsigned char good[] = "h2", wrong[] = "xx", list[] = "\x03" "abc" "\x02h2";
static unsigned role, facts, prefix, finish, attempts, waits, clears, classifications;
static int error, last_rc;
static int64_t wait_error;
static bool fail_setup;
static void *app_data;

/* Exercise mk_tls_prepare with the role/CA combinations admitted by
 * ws_upgrade. Stop explicit PEM cases at the first allocation failure.
 * No test depends on a machine's certificates or environment. */
static char method, context;
static SSL_CTX *const config = (SSL_CTX *)&context;
static const unsigned char host[] = "example.test", ca[] = "ca", cert[] = "cert", key[] = "key";
static int store_result;
static int stores, verifies, buffers, sessions, frees, hosts;
static bool preparing, explicit_ca;

const SSL_METHOD *TLS_client_method(void) {
    CHECK(role != MK_TLS_SERVER);
    return (const SSL_METHOD *)&method;
}
const SSL_METHOD *TLS_server_method(void) {
    CHECK(role == MK_TLS_SERVER);
    return (const SSL_METHOD *)&method;
}
SSL_CTX *SSL_CTX_new(const SSL_METHOD *m) {
    CHECK(preparing && m == (const SSL_METHOD *)&method);
    return config;
}
void SSL_CTX_free(SSL_CTX *ctx) { CHECK(ctx == config && ++frees == 1); }
long SSL_CTX_ctrl(SSL_CTX *ctx, int cmd, long value, void *arg) {
    CHECK(ctx == config && !arg);
    CHECK(cmd == SSL_CTRL_MODE || ((cmd == SSL_CTRL_SET_MIN_PROTO_VERSION ||
                                   cmd == SSL_CTRL_SET_MAX_PROTO_VERSION) && value == TLS1_3_VERSION));
    return 1;
}
void SSL_CTX_set_verify(SSL_CTX *ctx, int mode, SSL_verify_cb callback) {
    CHECK(ctx == config && !callback && ++verifies == 1);
    CHECK(mode == (SSL_VERIFY_PEER | (role == MK_TLS_SERVER ? SSL_VERIFY_FAIL_IF_NO_PEER_CERT : 0)));
}
int SSL_CTX_load_verify_store(SSL_CTX *ctx, const char *uri) {
    /* Keep the expectation out of MSVC's pooled string COMDAT. Otherwise
     * the linker can replace the provider's literal with the probe's. */
    static char expected[] = "org.openssl.winstore:";
    CHECK(ctx == config && role == MK_TLS_VERIFIED && verifies == 1 && !sessions && !frees);
    if (!uri || strcmp(uri, expected)) {
        fprintf(stderr, "unexpected Windows ROOT URI\n");
        exit(2);
    }
    CHECK(++stores == 1);
    return store_result;
}
BIO *BIO_new_mem_buf(const void *buf, int len) {
    if (explicit_ca) CHECK(verifies == 1 && buf == ca && len == 2);
    else CHECK(role == MK_TLS_SERVER && !verifies &&
               (buffers ? (buf == key && len == 3) : (buf == cert && len == 4)));
    ++buffers;
    return NULL;
}
int BIO_free(BIO *bio) { CHECK(!bio); return 0; }
void X509_free(X509 *x) { CHECK(!x); }
void EVP_PKEY_free(EVP_PKEY *pkey) { CHECK(!pkey); }
SSL *SSL_new(SSL_CTX *ctx) {
    CHECK(ctx == config && !frees && ++sessions == 1);
    CHECK(role == MK_TLS_CONNECT || (role == MK_TLS_VERIFIED && stores == 1 && store_result == 1));
    return channel;
}
void SSL_set_hostflags(SSL *ssl, unsigned flags) {
    CHECK(ssl == channel && role == MK_TLS_VERIFIED);
    CHECK(flags == (X509_CHECK_FLAG_NEVER_CHECK_SUBJECT | X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS));
}
int SSL_set1_host(SSL *ssl, const char *name) {
    CHECK(ssl == channel && role == MK_TLS_VERIFIED && strcmp(name, (const char *)host) == 0);
    ++hosts;
    return 1;
}
long SSL_ctrl(SSL *ssl, int cmd, long type, void *name) {
    CHECK(ssl == channel && cmd == SSL_CTRL_SET_TLSEXT_HOSTNAME && type == TLSEXT_NAMETYPE_host_name);
    CHECK(strcmp(name, (const char *)host) == 0);
    return 1;
}
int SSL_set_alpn_protos(SSL *ssl, const unsigned char *p, unsigned n) {
    CHECK(ssl == channel && n == 3 && !memcmp(p, "\x02h2", 3));
    return 0;
}
int SSL_set_fd(SSL *ssl, int fd) { CHECK(ssl == channel && fd == 7); return 1; }
void SSL_free(SSL *ssl) { CHECK(ssl == channel); }

static void prepare(enum mk_tls_mode mode, bool supplied, int response, int64_t expected) {
    const bool server = mode == MK_TLS_SERVER;
    role = mode;
    explicit_ca = supplied;
    store_result = response;
    stores = verifies = buffers = sessions = frees = hosts = 0;
    preparing = true;
    mk_tls *stream = NULL;
    CHECK(mk_tls_prepare(&stream, 7, mode, host, sizeof(host) - 1, supplied ? ca : NULL, supplied ? 2 : 0,
                         server ? cert : NULL, server ? 4 : 0, server ? key : NULL, server ? 3 : 0,
                         server || supplied ? NULL : good, server || supplied ? 0 : 2) == expected);
    CHECK(frees == 1 && stores == (mode == MK_TLS_VERIFIED));
    CHECK(verifies == (mode == MK_TLS_VERIFIED || supplied));
    CHECK(buffers == (supplied ? 1 : server ? 2 : 0));
    CHECK(sessions == !expected && hosts == (!expected && mode == MK_TLS_VERIFIED));
    CHECK(expected ? !stream : stream && stream->ssl == channel && stream->broken);
    mk_tls_free(stream);
    preparing = false;
}

/* Prefix bits, least significant first, encode ready read/write waits.
 * The leading one is the end marker. Terminal 0 succeeds, 1 errors,
 * 2/3 cancel on read/write, 4/5 expire on read/write. */
static int step(SSL *ssl, bool server) {
    CHECK(ssl == channel && server == (role == MK_TLS_SERVER));
    CHECK((app_data != NULL) == server && clears == 1 + attempts);
    CHECK(waits == attempts && classifications == attempts && ++attempts <= 5);
    if (prefix == 1 && !finish) return 1;
    unsigned bit = prefix == 1 ? finish : prefix;
    error = prefix == 1 && finish == 1 ? SSL_ERROR_SSL :
            (bit & 1) ? SSL_ERROR_WANT_WRITE : SSL_ERROR_WANT_READ;
    last_rc = prefix == 1 && finish == 1 ? 0 : -1;
    return last_rc;
}

void ERR_clear_error(void) {
    if (preparing) return;
    CHECK(clears == attempts && attempts == waits);
    ++clears;
}
int SSL_connect(SSL *ssl) { return step(ssl, false); }
int SSL_accept(SSL *ssl) { return step(ssl, true); }
int SSL_get_error(const SSL *ssl, int rc) {
    CHECK(ssl == channel && rc == last_rc && ++classifications == attempts);
    return error;
}
int64_t mk_tls_wait(struct slot *s, int writing, uint64_t deadline) {
    CHECK(s == &owner && writing == (error == SSL_ERROR_WANT_WRITE) && deadline == DEADLINE);
    CHECK(error == SSL_ERROR_WANT_WRITE || error == SSL_ERROR_WANT_READ);
    CHECK(classifications == attempts && waits + 1 == attempts);
    ++waits;
    if (prefix == 1) return wait_error;
    prefix >>= 1;
    return 0;
}
int SSL_set_ex_data(SSL *ssl, int index, void *ptr) {
    CHECK(role == MK_TLS_SERVER && ssl == channel && !index && (app_data == NULL) != (ptr == NULL));
    CHECK(ptr ? !clears : attempts > 0);
    if (fail_setup) return 0;
    app_data = ptr;
    return 1;
}
void SSL_get0_alpn_selected(const SSL *ssl, const unsigned char **p, unsigned *n) {
    CHECK(ssl == channel && !finish && !app_data);
    *n = (facts & 2) ? 2 : 0;
    *p = !*n ? NULL : (facts & 1) ? good : wrong;
}
X509 *SSL_get0_peer_certificate(const SSL *ssl) {
    CHECK(ssl == channel && !finish);
    return (facts & 16) ? (X509 *)&certificate : NULL;
}
long SSL_get_verify_result(const SSL *ssl) {
    CHECK(ssl == channel && !finish);
    return (facts & 8) ? X509_V_OK : X509_V_ERR_CERT_REJECTED;
}

int main(void) {
    prepare(MK_TLS_VERIFIED, false, 1, 0);
    prepare(MK_TLS_VERIFIED, false, 0, -71);
    prepare(MK_TLS_VERIFIED, false, -1, -71);
    prepare(MK_TLS_VERIFIED, false, 2, -71);
    prepare(MK_TLS_CONNECT, false, 0, 0);
    prepare(MK_TLS_CLIENT, true, 0, -12);
    prepare(MK_TLS_SERVER, true, 0, -12);
    prepare(MK_TLS_SERVER, false, 0, -12);
    /* A failed server setup must never enter the retry loop. */
    role = MK_TLS_SERVER;
    fail_setup = true;
    mk_tls failed = { channel, true, true };
    CHECK(mk_tls_handshake(&failed, &owner, MK_TLS_SERVER, list, sizeof(list) - 1, DEADLINE) == -12);
    CHECK(failed.broken && !app_data && !clears && !attempts && !waits);
    fail_setup = false;
    /* A 64-bit wait result with a zero low word must not trigger a retry. */
    role = MK_TLS_VERIFIED;
    finish = 3;
    prefix = 2;
    wait_error = -INT64_C(4294967296);
    mk_tls interrupted = { channel, true, true };
    CHECK(mk_tls_handshake(&interrupted, &owner, MK_TLS_VERIFIED, good, 2, DEADLINE) == wait_error);
    CHECK(interrupted.broken && attempts == 2 && waits == 2 && classifications == 2 && clears == 2);
    for (role = 0; role < 4; ++role) {
        const bool wire = role == MK_TLS_CLIENT || role == MK_TLS_SERVER;
        for (facts = 0; facts < 64; ++facts) {
            const unsigned char *alpn = wire ? list : good;
            unsigned len = (facts & 4) ? (wire ? (unsigned)sizeof(list) - 1 : 2) : 0;
            for (unsigned p = 1; p < 32; ++p) {
                for (finish = 0; finish < 6; ++finish) {
                    mk_tls stream = { channel, true, (facts & 32) != 0 };
                    attempts = waits = clears = classifications = 0;
                    prefix = p;
                    wait_error = finish < 4 ? -125 : -110;
                    int64_t rc = mk_tls_handshake(&stream, &owner, (enum mk_tls_mode)role,
                                                   alpn, len, DEADLINE);
                    CHECK(prefix == 1 && !app_data && stream.broken == (rc != 0));
                    CHECK(attempts == clears && attempts == waits + (finish < 2));
                    CHECK(attempts == classifications + !finish);
                    CHECK(attempts && (p >> (attempts - 1)) == 1);
                    CHECK(rc == 0 || rc == -71 || rc == -125 || rc == -110);
                    putchar(rc == 0 ? 'S' : rc == -71 ? 'F' : rc == -125 ? 'C' : 'T');
                }
            }
        }
    }
    return ferror(stdout) != 0;
}
