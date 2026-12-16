/* Internal boundary between the freestanding service slots and OpenSSL.
 * The slot owns the Winsock handle throughout the TLS session. */
#ifndef MAKOTO_WINDOWS_TLS_H
#define MAKOTO_WINDOWS_TLS_H
#include <stdint.h>

struct slot;
typedef struct mk_tls mk_tls;
enum mk_tls_mode { MK_TLS_CONNECT, MK_TLS_VERIFIED, MK_TLS_CLIENT };

int64_t mk_tls_wait(struct slot *, int writing, uint64_t deadline);
int64_t mk_tls_prepare(mk_tls **, uintptr_t fd, enum mk_tls_mode,
                       const uint8_t *host, uint64_t n, const uint8_t *ca, uint64_t ca_len,
                       const uint8_t *cert, uint64_t cert_len, const uint8_t *key, uint64_t key_len,
                       const uint8_t *alpn, uint64_t alpn_len);
int64_t mk_tls_handshake(mk_tls *, struct slot *, enum mk_tls_mode,
                         const uint8_t *alpn, uint64_t alpn_len, uint64_t deadline);
int64_t mk_tls_io(mk_tls *, struct slot *, const uint8_t *in, uint8_t *out, uint64_t n, uint64_t deadline);
int64_t mk_tls_info(mk_tls *, uint8_t *out, uint64_t cap, int der);
void mk_tls_shutdown(mk_tls *);
void mk_tls_free(mk_tls *);
#endif
