// Link shim for objects written by the arm64 backend. Every function has
// the text and the order of effects of the seed compiler's C runtime.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

uint32_t mk_entry(void);

static void check(_Bool b) {
    if (!b) {
        fputs("Makoto runtime check failed\n", stderr);
        exit(101);
    }
}

_Noreturn void mk_fault(void) {
    check(0);
    abort();
}

void mk_print_int(int64_t n) { check(printf("%lld", (long long)n) >= 0); }

void mk_print_uint(uint64_t n) { check(printf("%llu", (unsigned long long)n) >= 0); }

void mk_print_bool(uint64_t b) { check(fputs(b ? "true" : "false", stdout) >= 0); }

void mk_print_str(const uint8_t *data, uint64_t len) { check(fwrite(data, 1, len, stdout) == len); }

void mk_println(void) { check(putchar(10) != EOF); }

int main(void) {
    int code = (int)mk_entry();
    check(fflush(stdout) == 0);
    return code;
}
