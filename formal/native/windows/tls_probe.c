/* Link this probe to the exact /3 tls.obj. Only OpenSSL responses and the
 * scheduler wait are supplied by the test. No real sockets or keys here. */
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <openssl/ssl.h>
#include <openssl/err.h>
#include "tls.h"
#include "probe_layout.h"

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "TLS probe failed at line %d\n", __LINE__); exit(1); } } while (0)
#define DEADLINE UINT64_C(0x1020304050607080)

static struct slot { int marker; } owner;
static char connection, certificate;
static SSL *const channel = (SSL *)&connection;
static const unsigned char good[] = "h2", wrong[] = "xx", list[] = "\x03" "abc" "\x02h2";
static unsigned role, facts, prefix, finish, attempts, waits, clears;
static int error;
static void *app_data;

/* Prefix bits, least significant first, encode ready read/write waits.
 * The leading one is the end marker. Terminal 0 succeeds, 1 errors,
 * 2/3 cancel on read/write, 4/5 expire on read/write. */
static int step(SSL *ssl, bool server) {
    CHECK(ssl == channel && server == (role == MK_TLS_SERVER));
    CHECK((app_data != NULL) == server && clears == 1 + attempts);
    CHECK(waits == attempts && ++attempts <= 5);
    if (prefix == 1 && !finish) return 1;
    unsigned bit = prefix == 1 ? finish : prefix;
    error = prefix == 1 && finish == 1 ? SSL_ERROR_SSL :
            (bit & 1) ? SSL_ERROR_WANT_WRITE : SSL_ERROR_WANT_READ;
    return -1;
}

void ERR_clear_error(void) { ++clears; }
int SSL_connect(SSL *ssl) { return step(ssl, false); }
int SSL_accept(SSL *ssl) { return step(ssl, true); }
int SSL_get_error(const SSL *ssl, int rc) {
    CHECK(ssl == channel && rc == -1);
    return error;
}
int64_t mk_tls_wait(struct slot *s, int writing, uint64_t deadline) {
    CHECK(s == &owner && writing == (error == SSL_ERROR_WANT_WRITE) && deadline == DEADLINE);
    CHECK(error == SSL_ERROR_WANT_WRITE || error == SSL_ERROR_WANT_READ);
    ++waits;
    if (prefix == 1) return finish < 4 ? -125 : -110;
    prefix >>= 1;
    return 0;
}
int SSL_set_ex_data(SSL *ssl, int index, void *ptr) {
    CHECK(ssl == channel && !index && (app_data == NULL) != (ptr == NULL));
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
    for (role = 0; role < 4; ++role) {
        const bool wire = role == MK_TLS_CLIENT || role == MK_TLS_SERVER;
        for (facts = 0; facts < 64; ++facts) {
            const unsigned char *alpn = wire ? list : good;
            unsigned len = (facts & 4) ? (wire ? (unsigned)sizeof(list) - 1 : 2) : 0;
            for (unsigned p = 1; p < 32; ++p) {
                for (finish = 0; finish < 6; ++finish) {
                    mk_tls stream = { channel, true, (facts & 32) != 0 };
                    attempts = waits = clears = 0;
                    prefix = p;
                    int64_t rc = mk_tls_handshake(&stream, &owner, (enum mk_tls_mode)role,
                                                   alpn, len, DEADLINE);
                    CHECK(prefix == 1 && !app_data && stream.broken == (rc != 0));
                    CHECK(attempts == clears && attempts == waits + (finish < 2));
                    CHECK(attempts && (p >> (attempts - 1)) == 1);
                    CHECK(rc == 0 || rc == -71 || rc == -125 || rc == -110);
                    putchar(rc == 0 ? 'S' : rc == -71 ? 'F' : rc == -125 ? 'C' : 'T');
                }
            }
        }
    }
    return ferror(stdout) != 0;
}
