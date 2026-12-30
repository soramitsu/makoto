/* Bind the single instruction that cannot be expressed in portable Makoto. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

__attribute__((noinline)) static uint64_t reverse(uint64_t word) {
#if defined(__x86_64__)
#define ARCH "x86_64"
    __asm__ volatile(".byte 0x0f, 0xc8" : "+a"(word));
    return word;
#elif defined(__aarch64__)
#define ARCH "aarch64"
    register uint64_t x0 __asm__("x0") = word;
    __asm__ volatile(".inst 0x5ac00800" : "+r"(x0));
    return x0;
#else
#error Unsupported architecture
#endif
}

#include <byte_order.inc>

int main(void) {
    f_main();
    return puts(ARCH) < 0 || fflush(stdout) != 0;
}
