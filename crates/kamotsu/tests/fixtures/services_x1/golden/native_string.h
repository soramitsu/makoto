#ifndef MAKOTO_HEADER_13norito_string
#define MAKOTO_HEADER_13norito_string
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
typedef struct { uint8_t data[65535]; } makoto_13norito_string_a65535_uint8_t;
_Static_assert(offsetof(makoto_13norito_string_a65535_uint8_t, data) == 0 && sizeof(makoto_13norito_string_a65535_uint8_t) == 65535 * sizeof(uint8_t), "makoto_13norito_string_a65535_uint8_t layout");
typedef struct { makoto_13norito_string_a65535_uint8_t f0; uint64_t f1; } makoto_13norito_string_s15;
_Static_assert(offsetof(makoto_13norito_string_s15, f0) == 0, "makoto_13norito_string_s15 layout");
typedef struct { uint8_t *data; uint64_t len; } makoto_13norito_string_slice_uint8_t;
_Static_assert(offsetof(makoto_13norito_string_slice_uint8_t, data) == 0 && offsetof(makoto_13norito_string_slice_uint8_t, len) == 8 && sizeof(makoto_13norito_string_slice_uint8_t) == 16, "makoto_13norito_string_slice_uint8_t layout");
makoto_13norito_string_s15 makoto_13norito_string_7strings_prepare(const makoto_13norito_string_slice_uint8_t *v0, uint8_t *v1);
uint64_t makoto_13norito_string_7strings_encode(makoto_13norito_string_slice_uint8_t *v0, const makoto_13norito_string_slice_uint8_t *v1, const makoto_13norito_string_s15 *v2, uint64_t v3);
#endif
