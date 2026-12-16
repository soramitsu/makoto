#ifndef MAKOTO_HEADER_x3_612d62
#define MAKOTO_HEADER_x3_612d62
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
typedef struct { uint64_t f0; uint64_t f1; uint64_t f2; } makoto_x3_612d62_s0;
_Static_assert(offsetof(makoto_x3_612d62_s0, f0) == 0, "makoto_x3_612d62_s0 layout");
typedef struct { uint8_t *data; uint64_t len; } makoto_x3_612d62_slice_uint8_t;
_Static_assert(offsetof(makoto_x3_612d62_slice_uint8_t, data) == 0 && offsetof(makoto_x3_612d62_slice_uint8_t, len) == 8 && sizeof(makoto_x3_612d62_slice_uint8_t) == 16, "makoto_x3_612d62_slice_uint8_t layout");
makoto_x3_612d62_s0 makoto_x3_612d62_1m_select(uint8_t *v0, uint8_t v1, const makoto_x3_612d62_slice_uint8_t *v2, makoto_x3_612d62_s0 v3);
#endif
