/* Use mainCRTStartup for the statically linked provider. The embedded
 * service entry retains its own UTF-8 argument and environment handling. */
#if !defined(_WIN32) || !defined(_MT) || defined(_DLL)
#error The Windows provider requires the static CRT
#endif
extern int mk_crypto_init(void);
extern _Noreturn void makoto_service_entry(void);

int main(void) {
    if (mk_crypto_init() != 1) return 1;
    makoto_service_entry();
}
