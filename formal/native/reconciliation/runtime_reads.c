/* Exercise compiler output without altering any generated body. */
#define main sail_driver
#include MODEL
#undef main

int main(void) {
    const enum z__InstrEnc cases[] = {z__A64, z__A32, z__T16, z__T32};
    model_init();
    sail_int bits;
    CREATE(sail_int)(&bits);
    for (unsigned i = 0; i < 4; ++i) {
        zwidth(&bits, cases[i]);
        if (z__ThisInstrEnc != cases[i] || have_exception) return 2;
        zouter(cases[i]);
        if (have_exception && (*current_exception).kind != Kind_zOther) return 3;
        printf("%u %ld %d %d\n", i, mpz_get_si(bits), have_exception, zafter);
        have_exception = false;
    }
    KILL(sail_int)(&bits);
    model_fini();
    return 0;
}
