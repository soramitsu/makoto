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



typedef struct { uint8_t sentinel; } mk_unit;
_Static_assert(sizeof(mk_unit) == 1, "mk_unit layout");

static mk_unit mk_fn5(void);
static mk_unit mk_fn6(void);
static mk_unit mk_fn7(void);




static mk_unit mk_fn5(void) {
    (void)fwrite("\157\156\145", 1, 3, stdout);
    return (mk_unit){0};
}
static mk_unit mk_fn6(void) {
    (void)fwrite("\164\167\157", 1, 3, stdout);
    return (mk_unit){0};
}
static mk_unit mk_fn7(void) {
    return (mk_unit){0};
}
int main(int argc, char **argv) {
    (void)&mk_fn5;
    (void)&mk_fn6;
    (void)&mk_fn7;
    if (argc != 2 || !argv[1][0]) return 2;
    size_t selected = 0;
    for (const char *p = argv[1]; *p; ++p) {
        if (*p < '0' || *p > '9') return 2;
        size_t digit = (size_t)(*p - '0');
        if (selected > (SIZE_MAX - digit) / 10) return 2;
        selected = selected * 10 + digit;
    }
    switch (selected) {
        case 0: (void)mk_fn5(); return 0;
        case 1: (void)mk_fn6(); return 0;
        default: return 2;
    }
}
