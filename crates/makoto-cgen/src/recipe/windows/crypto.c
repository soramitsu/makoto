/* The provisioned Windows provider uses the static CRT and the SDK headers.
 * Keep those headers out of the freestanding program and services objects. */
#if !defined(_WIN32) || !defined(_MT) || defined(_DLL)
#error The Windows provider requires /MT
#endif
#if !defined(MK_CRYPTO) || !defined(MK_BLS)
#error The Windows provider includes both OpenSSL and blst
#endif

#include "host_crypto.c"

/* Called by the CRT entry bridge before either TLS or crypto can run.
 * Match host_io.c: no configuration file or process exit handler. */
int mk_crypto_init(void) {
    return OPENSSL_init_crypto(OPENSSL_INIT_NO_LOAD_CONFIG | OPENSSL_INIT_NO_ATEXIT, NULL);
}
