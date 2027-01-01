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

static inline uint64_t mk_i_mask(unsigned width) {
    return UINT64_MAX >> ((64U - width) & 63U);
}

static inline uint64_t mk_i_narrow(uint64_t x, unsigned width) {
    return x & mk_i_mask(width);
}

static inline uint64_t mk_i_neg(uint64_t x, unsigned width) {
    return mk_i_narrow(UINT64_C(0) - x, width);
}

static inline int mk_i_negative(uint64_t x, unsigned width, int is_signed) {
    return is_signed && x > (mk_i_mask(width) >> 1);
}

static inline uint64_t mk_i_magnitude(uint64_t x, unsigned width, int negative) {
    return negative ? mk_i_neg(x, width) : x;
}


static void mk_decimal_pair(unsigned char *out, unsigned pair) {
    static const unsigned char pairs[] =
        "00010203040506070809" "10111213141516171819" "20212223242526272829"
        "30313233343536373839" "40414243444546474849" "50515253545556575859"
        "60616263646566676869" "70717273747576777879" "80818283848586878889"
        "90919293949596979899";
    /* Console bytes are ASCII even with a different C execution character set. */
    out[0] = (unsigned char)(0x30u + (pairs[2u * pair] - (unsigned char)'0'));
    out[1] = (unsigned char)(0x30u + (pairs[2u * pair + 1u] - (unsigned char)'0'));
}

static void mk_decimal_byte(uint64_t magnitude, uint8_t negative, unsigned char byte) {
    unsigned char bytes[22];
    size_t i = sizeof bytes;
    bytes[--i] = byte;
    while (magnitude >= UINT64_C(100)) {
        i -= 2;
        mk_decimal_pair(bytes + i, (unsigned)(magnitude % UINT64_C(100)));
        magnitude /= UINT64_C(100);
    }
    if (magnitude >= UINT64_C(10)) {
        i -= 2;
        mk_decimal_pair(bytes + i, (unsigned)magnitude);
    } else {
        bytes[--i] = (unsigned char)(0x30u + magnitude);
    }
    if (negative) bytes[--i] = 0x2d;
    (void)fwrite(bytes + i, 1, sizeof bytes - i, stdout);
}

static mk_unit mk_fn5(void) {
    mk_decimal_byte(mk_i_magnitude(UINT64_C(9223372036854775808), 64, mk_i_negative(UINT64_C(9223372036854775808), 64, 1)), mk_i_negative(UINT64_C(9223372036854775808), 64, 1), 10);
    (void)fflush(stdout);
    mk_decimal_byte(mk_i_magnitude(UINT64_C(18446744073709551615), 64, mk_i_negative(UINT64_C(18446744073709551615), 64, 1)), mk_i_negative(UINT64_C(18446744073709551615), 64, 1), 10);
    (void)fflush(stdout);
    mk_decimal_byte(mk_i_magnitude(UINT64_C(0), 64, mk_i_negative(UINT64_C(0), 64, 1)), mk_i_negative(UINT64_C(0), 64, 1), 10);
    (void)fflush(stdout);
    mk_decimal_byte(mk_i_magnitude(UINT64_C(9223372036854775807), 64, mk_i_negative(UINT64_C(9223372036854775807), 64, 1)), mk_i_negative(UINT64_C(9223372036854775807), 64, 1), 10);
    (void)fflush(stdout);
    mk_decimal_byte(UINT64_C(0), 0, 10);
    (void)fflush(stdout);
    mk_decimal_byte(UINT64_C(1), 0, 10);
    (void)fflush(stdout);
    mk_decimal_byte(UINT64_C(18446744073709551615), 0, 10);
    (void)fflush(stdout);
    (void)fwrite((0) ? "\164\162\165\145" : "\146\141\154\163\145", 1, (0) ? 4 : 5, stdout);
    (void)fwrite((1) ? "\164\162\165\145" : "\146\141\154\163\145", 1, (1) ? 4 : 5, stdout);
    (void)fwrite("\000\067\042\134\045\015\303\251\377\000\071", 1, 11, stdout);
    return (mk_unit){0};
}
int main(void) {
    (void)&mk_fn5;
    (void)mk_fn5();
    return 0;
}
