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




static uint8_t mk_fn5(void);




static uint8_t mk_fn5(void) {
    (void)fwrite("\142\157\165\156\144\145\144\040\151\155\141\147\145\012", 1, 14, stdout);
    (void)fflush(stdout);
    return UINT64_C(7);
}
int main(void) {
    (void)&mk_fn5;
    return (int)mk_fn5();
}
