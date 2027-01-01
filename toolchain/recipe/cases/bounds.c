/* Generated from Makoto Core. */
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <limits.h>
#include <string.h>
_Static_assert(CHAR_BIT == 8 && UCHAR_MAX == 255, "byte width");
_Static_assert(sizeof(uint8_t) == 1 && sizeof(uint16_t) == 2 &&
               sizeof(uint32_t) == 4 && sizeof(uint64_t) == 8, "word widths");
_Static_assert(INT64_MIN == -INT64_MAX - 1, "signed interpretation");
_Static_assert(sizeof(unsigned int) <= sizeof(uint64_t), "unsigned arithmetic promotions");
_Static_assert(sizeof(void *) == 8 && sizeof(uintptr_t) == 8 &&
               sizeof(size_t) == 8, "target pointer and length widths");



typedef struct { uint8_t sentinel; } mk_a0_uint8_t;
_Static_assert(sizeof(mk_a0_uint8_t) == 1, "mk_a0_uint8_t layout");

static uint8_t mk_fn5(void);
static _Noreturn void mk_checked_fault(const char *message, size_t length, int status) {
    (void)fwrite(message, 1, length, stderr);
    exit(status);
}




static uint8_t mk_fn5(void) {
    mk_a0_uint8_t v0;
    (void)&v0;
    uint64_t v1;
    (void)&v1;
    uint8_t v2;
    (void)&v2;
    (void)fwrite("\142\145\146\157\162\145", 1, 6, stdout);
    v0 = (mk_a0_uint8_t){0};
    if (UINT64_C(18446744073709551615) >= UINT64_C(0)) {
        mk_checked_fault("\155\141\151\156\072\072\155\141\151\156\043\163\062\056\142\157\165\156\144\163\056\061\040\074\147\145\156\145\162\141\164\145\144\076\012", 35, 101);
    }
    v1 = UINT64_C(18446744073709551615);
    (void)fwrite("\141\146\164\145\162", 1, 5, stdout);
    (uint8_t){0} = UINT64_C(7);
    v2 = (uint8_t){0};
    return v2;
}
int main(void) {
    (void)&mk_fn5;
    return (int)mk_fn5();
}
