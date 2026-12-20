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

#if defined(__clang__) || defined(__GNUC__)
#define MK_UNUSED_LOCAL __attribute__((unused))
#else
#define MK_UNUSED_LOCAL
#endif
typedef unsigned __int128 mk_u128;
typedef __int128 mk_s128;
_Static_assert(sizeof(mk_u128) == 16 && sizeof(mk_s128) == 16, "128-bit integer widths");


typedef struct { uint8_t sentinel; } mk_unit;
_Static_assert(sizeof(mk_unit) == 1, "mk_unit layout");
typedef struct { uint32_t data[8]; } mk_a8_uint32_t;
_Static_assert(offsetof(mk_a8_uint32_t, data) == 0 && sizeof(mk_a8_uint32_t) == 8 * sizeof(uint32_t), "mk_a8_uint32_t layout");
typedef struct { uint8_t data[64]; } mk_a64_uint8_t;
_Static_assert(offsetof(mk_a64_uint8_t, data) == 0 && sizeof(mk_a64_uint8_t) == 64 * sizeof(uint8_t), "mk_a64_uint8_t layout");
typedef struct { mk_a8_uint32_t f0; mk_a64_uint8_t f1; uint64_t f2; } mk_s4;
_Static_assert(offsetof(mk_s4, f0) == 0, "mk_s4 layout");
typedef struct { mk_s4 f0; mk_a64_uint8_t f1; } mk_s0;
_Static_assert(offsetof(mk_s0, f0) == 0, "mk_s0 layout");
typedef struct { uint8_t *data; uint64_t len; } mk_slice_uint8_t;
_Static_assert(offsetof(mk_slice_uint8_t, data) == 0 && offsetof(mk_slice_uint8_t, len) == 8 && sizeof(mk_slice_uint8_t) == 16, "mk_slice_uint8_t layout");
typedef struct { uint8_t data[32]; } mk_a32_uint8_t;
_Static_assert(offsetof(mk_a32_uint8_t, data) == 0 && sizeof(mk_a32_uint8_t) == 32 * sizeof(uint8_t), "mk_a32_uint8_t layout");
typedef struct { uint8_t data[131]; } mk_a131_uint8_t;
_Static_assert(offsetof(mk_a131_uint8_t, data) == 0 && sizeof(mk_a131_uint8_t) == 131 * sizeof(uint8_t), "mk_a131_uint8_t layout");
typedef struct { uint8_t data[54]; } mk_a54_uint8_t;
_Static_assert(offsetof(mk_a54_uint8_t, data) == 0 && sizeof(mk_a54_uint8_t) == 54 * sizeof(uint8_t), "mk_a54_uint8_t layout");
typedef struct { uint8_t data[20]; } mk_a20_uint8_t;
_Static_assert(offsetof(mk_a20_uint8_t, data) == 0 && sizeof(mk_a20_uint8_t) == 20 * sizeof(uint8_t), "mk_a20_uint8_t layout");
typedef struct { uint8_t data[8]; } mk_a8_uint8_t;
_Static_assert(offsetof(mk_a8_uint8_t, data) == 0 && sizeof(mk_a8_uint8_t) == 8 * sizeof(uint8_t), "mk_a8_uint8_t layout");
typedef struct { uint8_t data[31]; } mk_a31_uint8_t;
_Static_assert(offsetof(mk_a31_uint8_t, data) == 0 && sizeof(mk_a31_uint8_t) == 31 * sizeof(uint8_t), "mk_a31_uint8_t layout");
typedef struct { uint32_t data[5]; } mk_a5_uint32_t;
_Static_assert(offsetof(mk_a5_uint32_t, data) == 0 && sizeof(mk_a5_uint32_t) == 5 * sizeof(uint32_t), "mk_a5_uint32_t layout");
typedef struct { mk_a5_uint32_t f0; mk_a64_uint8_t f1; uint64_t f2; } mk_s3;
_Static_assert(offsetof(mk_s3, f0) == 0, "mk_s3 layout");
typedef struct { mk_s3 f0; mk_a64_uint8_t f1; } mk_s1;
_Static_assert(offsetof(mk_s1, f0) == 0, "mk_s1 layout");
typedef struct { uint8_t data[19]; } mk_a19_uint8_t;
_Static_assert(offsetof(mk_a19_uint8_t, data) == 0 && sizeof(mk_a19_uint8_t) == 19 * sizeof(uint8_t), "mk_a19_uint8_t layout");
typedef struct { uint32_t tag; } mk_e5;
_Static_assert(offsetof(mk_e5, tag) == 0 && sizeof(mk_e5) == 4, "mk_e5 layout");
typedef struct { uint64_t data[8]; } mk_a8_uint64_t;
_Static_assert(offsetof(mk_a8_uint64_t, data) == 0 && sizeof(mk_a8_uint64_t) == 8 * sizeof(uint64_t), "mk_a8_uint64_t layout");
typedef struct { uint8_t data[128]; } mk_a128_uint8_t;
_Static_assert(offsetof(mk_a128_uint8_t, data) == 0 && sizeof(mk_a128_uint8_t) == 128 * sizeof(uint8_t), "mk_a128_uint8_t layout");
typedef struct { mk_e5 f0; mk_a8_uint64_t f1; mk_a128_uint8_t f2; uint64_t f3; uint64_t f4; } mk_s6;
_Static_assert(offsetof(mk_s6, f0) == 0, "mk_s6 layout");
typedef struct { mk_s6 f0; mk_a128_uint8_t f1; } mk_s2;
_Static_assert(offsetof(mk_s2, f0) == 0, "mk_s2 layout");
typedef struct { uint8_t data[63]; } mk_a63_uint8_t;
_Static_assert(offsetof(mk_a63_uint8_t, data) == 0 && sizeof(mk_a63_uint8_t) == 63 * sizeof(uint8_t), "mk_a63_uint8_t layout");
typedef struct { uint32_t data[80]; } mk_a80_uint32_t;
_Static_assert(offsetof(mk_a80_uint32_t, data) == 0 && sizeof(mk_a80_uint32_t) == 80 * sizeof(uint32_t), "mk_a80_uint32_t layout");
typedef struct { uint8_t sentinel; } mk_a0_uint8_t;
_Static_assert(sizeof(mk_a0_uint8_t) == 1, "mk_a0_uint8_t layout");
typedef struct { uint8_t data[3]; } mk_a3_uint8_t;
_Static_assert(offsetof(mk_a3_uint8_t, data) == 0 && sizeof(mk_a3_uint8_t) == 3 * sizeof(uint8_t), "mk_a3_uint8_t layout");
typedef struct { uint8_t data[56]; } mk_a56_uint8_t;
_Static_assert(offsetof(mk_a56_uint8_t, data) == 0 && sizeof(mk_a56_uint8_t) == 56 * sizeof(uint8_t), "mk_a56_uint8_t layout");
typedef struct { uint8_t data[24]; } mk_a24_uint8_t;
_Static_assert(offsetof(mk_a24_uint8_t, data) == 0 && sizeof(mk_a24_uint8_t) == 24 * sizeof(uint8_t), "mk_a24_uint8_t layout");
typedef struct { uint8_t data[36]; } mk_a36_uint8_t;
_Static_assert(offsetof(mk_a36_uint8_t, data) == 0 && sizeof(mk_a36_uint8_t) == 36 * sizeof(uint8_t), "mk_a36_uint8_t layout");
typedef struct { uint32_t data[64]; } mk_a64_uint32_t;
_Static_assert(offsetof(mk_a64_uint32_t, data) == 0 && sizeof(mk_a64_uint32_t) == 64 * sizeof(uint32_t), "mk_a64_uint32_t layout");
typedef struct { uint8_t data[28]; } mk_a28_uint8_t;
_Static_assert(offsetof(mk_a28_uint8_t, data) == 0 && sizeof(mk_a28_uint8_t) == 28 * sizeof(uint8_t), "mk_a28_uint8_t layout");
typedef struct { uint8_t data[55]; } mk_a55_uint8_t;
_Static_assert(offsetof(mk_a55_uint8_t, data) == 0 && sizeof(mk_a55_uint8_t) == 55 * sizeof(uint8_t), "mk_a55_uint8_t layout");
typedef struct { uint8_t data[65]; } mk_a65_uint8_t;
_Static_assert(offsetof(mk_a65_uint8_t, data) == 0 && sizeof(mk_a65_uint8_t) == 65 * sizeof(uint8_t), "mk_a65_uint8_t layout");
typedef struct { uint8_t data[2]; } mk_a2_uint8_t;
_Static_assert(offsetof(mk_a2_uint8_t, data) == 0 && sizeof(mk_a2_uint8_t) == 2 * sizeof(uint8_t), "mk_a2_uint8_t layout");
typedef struct { uint64_t data[80]; } mk_a80_uint64_t;
_Static_assert(offsetof(mk_a80_uint64_t, data) == 0 && sizeof(mk_a80_uint64_t) == 80 * sizeof(uint64_t), "mk_a80_uint64_t layout");
typedef struct { uint8_t data[111]; } mk_a111_uint8_t;
_Static_assert(offsetof(mk_a111_uint8_t, data) == 0 && sizeof(mk_a111_uint8_t) == 111 * sizeof(uint8_t), "mk_a111_uint8_t layout");
typedef struct { uint8_t data[48]; } mk_a48_uint8_t;
_Static_assert(offsetof(mk_a48_uint8_t, data) == 0 && sizeof(mk_a48_uint8_t) == 48 * sizeof(uint8_t), "mk_a48_uint8_t layout");
typedef struct { uint8_t data[112]; } mk_a112_uint8_t;
_Static_assert(offsetof(mk_a112_uint8_t, data) == 0 && sizeof(mk_a112_uint8_t) == 112 * sizeof(uint8_t), "mk_a112_uint8_t layout");
typedef struct { uint8_t data[129]; } mk_a129_uint8_t;
_Static_assert(offsetof(mk_a129_uint8_t, data) == 0 && sizeof(mk_a129_uint8_t) == 129 * sizeof(uint8_t), "mk_a129_uint8_t layout");
typedef struct { uint8_t data[127]; } mk_a127_uint8_t;
_Static_assert(offsetof(mk_a127_uint8_t, data) == 0 && sizeof(mk_a127_uint8_t) == 127 * sizeof(uint8_t), "mk_a127_uint8_t layout");
typedef struct { uint8_t data[1]; } mk_a1_uint8_t;
_Static_assert(offsetof(mk_a1_uint8_t, data) == 0 && sizeof(mk_a1_uint8_t) == 1 * sizeof(uint8_t), "mk_a1_uint8_t layout");
typedef struct { uint8_t data[4]; } mk_a4_uint8_t;
_Static_assert(offsetof(mk_a4_uint8_t, data) == 0 && sizeof(mk_a4_uint8_t) == 4 * sizeof(uint8_t), "mk_a4_uint8_t layout");
typedef struct { uint64_t data[4]; } mk_a4_uint64_t;
_Static_assert(offsetof(mk_a4_uint64_t, data) == 0 && sizeof(mk_a4_uint64_t) == 4 * sizeof(uint64_t), "mk_a4_uint64_t layout");
typedef struct { mk_a4_uint64_t f0; mk_a4_uint64_t f1; mk_a4_uint64_t f2; } mk_s7;
_Static_assert(offsetof(mk_s7, f0) == 0, "mk_s7 layout");
typedef struct { uint8_t data[33]; } mk_a33_uint8_t;
_Static_assert(offsetof(mk_a33_uint8_t, data) == 0 && sizeof(mk_a33_uint8_t) == 33 * sizeof(uint8_t), "mk_a33_uint8_t layout");
typedef struct { mk_s7 data[16]; } mk_a16_mk_s7;
_Static_assert(offsetof(mk_a16_mk_s7, data) == 0 && sizeof(mk_a16_mk_s7) == 16 * sizeof(mk_s7), "mk_a16_mk_s7 layout");
typedef struct { mk_a4_uint64_t f0; mk_a4_uint64_t f1; } mk_s9;
_Static_assert(offsetof(mk_s9, f0) == 0, "mk_s9 layout");
typedef struct { uint8_t data[72]; } mk_a72_uint8_t;
_Static_assert(offsetof(mk_a72_uint8_t, data) == 0 && sizeof(mk_a72_uint8_t) == 72 * sizeof(uint8_t), "mk_a72_uint8_t layout");
typedef struct { uint64_t f0; uint64_t f1; } mk_s8;
_Static_assert(offsetof(mk_s8, f0) == 0, "mk_s8 layout");
typedef struct { uint8_t data[97]; } mk_a97_uint8_t;
_Static_assert(offsetof(mk_a97_uint8_t, data) == 0 && sizeof(mk_a97_uint8_t) == 97 * sizeof(uint8_t), "mk_a97_uint8_t layout");

static mk_unit mk_fn5(void);
static mk_s0 mk_fn6(mk_slice_uint8_t *v0);
static mk_unit mk_fn7(mk_s0 *restrict v0, mk_slice_uint8_t *v1);
static mk_a32_uint8_t mk_fn8(mk_s0 *v0);
static mk_a32_uint8_t mk_fn9(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1);
static uint8_t mk_fn10(mk_s0 *v0, mk_slice_uint8_t *v1);
static uint8_t mk_fn11(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1);
static uint8_t mk_fn12(mk_slice_uint8_t *v0, mk_a32_uint8_t *v1, uint64_t v2);
static uint64_t mk_fn13(uint8_t v0, uint8_t v1);
static mk_unit mk_fn14(void);
static mk_unit mk_fn15(void);
static mk_s1 mk_fn16(mk_slice_uint8_t *v0);
static mk_unit mk_fn17(mk_s1 *restrict v0, mk_slice_uint8_t *v1);
static mk_a20_uint8_t mk_fn18(mk_s1 *v0);
static mk_a20_uint8_t mk_fn19(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1);
static uint8_t mk_fn20(mk_s1 *v0, mk_slice_uint8_t *v1);
static uint8_t mk_fn21(mk_slice_uint8_t *v0, mk_a20_uint8_t *v1, uint64_t v2);
static mk_unit mk_fn22(void);
static mk_s2 mk_fn23(mk_slice_uint8_t *v0);
static mk_unit mk_fn24(mk_s2 *restrict v0, mk_slice_uint8_t *v1);
static mk_a64_uint8_t mk_fn25(mk_s2 *v0);
static mk_a64_uint8_t mk_fn26(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1);
static uint8_t mk_fn27(mk_s2 *v0, mk_slice_uint8_t *v1);
static uint8_t mk_fn28(mk_slice_uint8_t *v0, mk_a64_uint8_t *v1, uint64_t v2);
static mk_unit mk_fn29(void);
static mk_s3 mk_fn30(void);
static mk_unit mk_fn31(mk_s3 *restrict v0, mk_slice_uint8_t *v1);
static mk_a20_uint8_t mk_fn32(mk_s3 *v0);
static mk_a20_uint8_t mk_fn33(mk_slice_uint8_t *v0);
static uint32_t mk_fn34(uint32_t v0, uint32_t v1);
static mk_unit mk_fn35(mk_a5_uint32_t *restrict v0, mk_a64_uint8_t *v1);
static mk_unit mk_fn36(mk_a64_uint8_t *restrict v0, uint64_t v1);
static mk_unit mk_fn37(mk_a64_uint8_t *restrict v0, uint64_t v1);
static uint64_t mk_fn38(uint64_t v0);
static mk_unit mk_fn39(void);
static mk_unit mk_fn40(void);
static mk_s4 mk_fn41(void);
static mk_unit mk_fn42(mk_a8_uint32_t *restrict v0, mk_a64_uint8_t *v1);
static mk_unit mk_fn43(mk_s4 *restrict v0, mk_slice_uint8_t *v1);
static mk_a32_uint8_t mk_fn44(mk_s4 *v0);
static mk_a32_uint8_t mk_fn45(mk_slice_uint8_t *v0);
static mk_a28_uint8_t mk_fn46(mk_slice_uint8_t *v0);
static uint32_t mk_fn47(uint32_t v0, uint32_t v1);
static mk_unit mk_fn48(mk_a64_uint8_t *restrict v0, uint64_t v1);
static mk_unit mk_fn49(mk_a64_uint8_t *restrict v0, uint64_t v1);
static mk_unit mk_fn50(void);
static mk_unit mk_fn51(void);
static mk_unit mk_fn52(void);
static mk_s6 mk_fn53(mk_e5 v0);
static uint8_t mk_fn54(mk_s6 *restrict v0, mk_slice_uint8_t *v1, uint64_t v2);
static mk_unit mk_fn55(mk_s6 *restrict v0, mk_slice_uint8_t *v1);
static uint8_t mk_fn56(mk_s6 *v0, mk_slice_uint8_t *v1);
static mk_a64_uint8_t mk_fn57(mk_s6 *v0);
static uint8_t mk_fn58(mk_e5 v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2);
static uint64_t mk_fn59(uint64_t v0, uint32_t v1);
static mk_unit mk_fn60(mk_a8_uint64_t *restrict v0, mk_a128_uint8_t *v1);
static mk_unit mk_fn61(mk_a128_uint8_t *restrict v0, uint64_t v1);
static mk_unit mk_fn62(mk_a128_uint8_t *restrict v0, uint64_t v1, uint64_t v2);
static mk_unit mk_fn63(void);
static mk_unit mk_fn64(void);
static mk_unit mk_fn65(void);
static uint8_t mk_fn66(mk_slice_uint8_t *v0);
static uint8_t mk_fn67(mk_slice_uint8_t *v0, mk_a65_uint8_t *restrict v1);
static uint8_t mk_fn68(mk_slice_uint8_t *v0, mk_a33_uint8_t *restrict v1);
static uint8_t mk_fn69(mk_a32_uint8_t *v0, mk_a32_uint8_t *v1, mk_a65_uint8_t *restrict v2);
static uint8_t mk_fn70(mk_a32_uint8_t *v0);
static uint8_t mk_fn71(mk_a32_uint8_t *v0, mk_a65_uint8_t *restrict v1);
static uint8_t mk_fn72(mk_slice_uint8_t *v0, mk_a32_uint8_t *v1, mk_a32_uint8_t *v2, mk_a32_uint8_t *v3);
static uint8_t mk_fn73(mk_slice_uint8_t *v0, mk_a32_uint8_t *v1, mk_a32_uint8_t *v2, mk_a32_uint8_t *v3);
static uint8_t mk_fn74(mk_slice_uint8_t *v0, mk_a32_uint8_t *v1, mk_slice_uint8_t *v2);
static uint8_t mk_fn75(mk_slice_uint8_t *v0, mk_a32_uint8_t *v1, mk_slice_uint8_t *v2);
static uint8_t mk_fn76(mk_slice_uint8_t *v0, mk_a64_uint8_t *restrict v1);
static uint64_t mk_fn77(mk_a64_uint8_t *v0, mk_a72_uint8_t *restrict v1);
static uint8_t mk_fn78(mk_a32_uint8_t *v0, mk_a32_uint8_t *v1, mk_a32_uint8_t *v2, mk_a64_uint8_t *restrict v3);
static uint8_t mk_fn79(mk_a32_uint8_t *v0, mk_a32_uint8_t *v1, mk_a32_uint8_t *restrict v2);
static uint8_t mk_fn80(mk_a32_uint8_t *v0, mk_a32_uint8_t *v1, mk_a64_uint8_t *restrict v2);
static uint8_t mk_fn81(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_a32_uint8_t *v2, mk_a32_uint8_t *v3);
static uint8_t mk_fn82(mk_a32_uint8_t *v0, mk_slice_uint8_t *v1, mk_a64_uint8_t *restrict v2);
static mk_s8 mk_fn83(uint64_t v0, uint64_t v1, uint64_t v2);
static mk_s8 mk_fn84(uint64_t v0, uint64_t v1, uint64_t v2);
static mk_s8 mk_fn85(uint64_t v0, uint64_t v1, uint64_t v2, uint64_t v3);
static mk_a4_uint64_t mk_fn86(mk_a4_uint64_t v0, mk_a4_uint64_t v1, uint64_t v2);
static uint64_t mk_fn87(uint64_t v0, uint64_t v1);
static uint8_t mk_fn88(mk_a4_uint64_t v0, mk_a4_uint64_t v1);
static uint8_t mk_fn89(mk_a4_uint64_t v0);
static mk_a4_uint64_t mk_fn90(mk_a4_uint64_t v0, mk_a4_uint64_t v1);
static mk_a4_uint64_t mk_fn91(mk_a4_uint64_t v0, mk_a4_uint64_t v1, mk_a4_uint64_t v2);
static mk_a4_uint64_t mk_fn92(mk_a4_uint64_t v0, mk_a4_uint64_t v1);
static mk_a4_uint64_t mk_fn93(mk_a4_uint64_t v0, mk_a4_uint64_t v1);
static mk_a4_uint64_t mk_fn94(mk_a4_uint64_t v0, mk_a4_uint64_t v1);
static mk_a4_uint64_t mk_fn95(mk_a4_uint64_t v0, mk_a4_uint64_t v1);
static mk_a4_uint64_t mk_fn96(mk_a4_uint64_t v0);
static mk_a4_uint64_t mk_fn97(mk_a4_uint64_t v0);
static mk_a4_uint64_t mk_fn98(mk_a4_uint64_t v0);
static mk_a4_uint64_t mk_fn99(mk_a4_uint64_t v0, mk_a4_uint64_t v1);
static mk_a4_uint64_t mk_fn100(mk_a4_uint64_t v0);
static mk_a4_uint64_t mk_fn101(mk_a4_uint64_t v0);
static mk_a4_uint64_t mk_fn102(mk_a4_uint64_t v0);
static mk_a4_uint64_t mk_fn103(mk_a4_uint64_t v0, mk_a4_uint64_t v1);
static mk_a4_uint64_t mk_fn104(mk_a4_uint64_t v0);
static mk_a4_uint64_t mk_fn105(mk_slice_uint8_t *v0, uint64_t v1);
static mk_unit mk_fn106(mk_a4_uint64_t v0, mk_slice_uint8_t *v1, uint64_t v2);
static uint8_t mk_fn107(mk_a32_uint8_t *v0);
static mk_s7 mk_fn108(mk_s7 v0, mk_s7 v1);
static mk_s7 mk_fn109(mk_s7 v0);
mk_s7 mk_fn110(mk_s7 v0, mk_s7 v1, uint64_t v2);
static mk_a16_mk_s7 mk_fn111(mk_s7 v0);
static uint64_t mk_fn112(mk_a4_uint64_t v0, uint64_t v1);
mk_s7 mk_fn113(mk_a16_mk_s7 *v0, uint64_t v1);
static mk_s7 mk_fn114(mk_a4_uint64_t v0, mk_a16_mk_s7 *v1);
static mk_s7 mk_fn115(mk_a4_uint64_t v0, mk_a4_uint64_t v1, mk_s7 v2);
static mk_s9 mk_fn116(mk_s7 v0);
static uint8_t mk_fn117(mk_slice_uint8_t *v0, mk_s7 *restrict v1);
static mk_a65_uint8_t mk_fn118(mk_a4_uint64_t v0, mk_a4_uint64_t v1);
static mk_a33_uint8_t mk_fn119(mk_a4_uint64_t v0, mk_a4_uint64_t v1);
static uint8_t mk_fn120(mk_a32_uint8_t *v0, mk_a4_uint64_t *restrict v1);
static uint8_t mk_fn121(mk_slice_uint8_t *v0, mk_a32_uint8_t *v1, mk_a32_uint8_t *v2, mk_a32_uint8_t *v3, uint8_t v4);
static mk_a32_uint8_t mk_fn122(mk_slice_uint8_t *v0, uint64_t v1);
static uint64_t mk_fn123(mk_slice_uint8_t *v0, uint64_t v1, mk_a64_uint8_t *restrict v2, uint64_t v3);
static uint64_t mk_fn124(mk_a64_uint8_t *v0, uint64_t v1, mk_a72_uint8_t *restrict v2, uint64_t v3);
static uint8_t mk_fn125(mk_a32_uint8_t *v0, mk_a32_uint8_t *v1, mk_a32_uint8_t *v2, mk_a64_uint8_t *restrict v3);
static mk_a32_uint8_t mk_fn126(mk_a32_uint8_t *v0, mk_slice_uint8_t *v1, uint64_t v2);
static uint8_t mk_fn127(mk_a32_uint8_t *v0, mk_a32_uint8_t *v1, mk_a32_uint8_t *restrict v2);
static uint8_t mk_fn128(mk_a32_uint8_t *v0, mk_a32_uint8_t *v1, mk_a64_uint8_t *restrict v2);

static inline uint64_t mk_i_mask(unsigned width) {
    return UINT64_MAX >> ((64U - width) & 63U);
}

static inline uint64_t mk_i_narrow(uint64_t x, unsigned width) {
    return x & mk_i_mask(width);
}

static inline uint64_t mk_i_shr(uint64_t x, uint64_t k, unsigned width, int is_signed) {
    k &= (width - 1U) & 63U;
    if (!is_signed) return x >> k;
    uint64_t mask = mk_i_mask(width);
    uint64_t sign = (mask >> 1) + 1;
    // x ^ sign biases the signed value by 2^(width-1), a multiple of 2^k.
    // Subtracting the shifted bias recovers the floor quotient, modulo the word width.
    return (((x ^ sign) >> k) - (sign >> k)) & mask;
}

static inline uint64_t mk_i_udivrem(uint64_t a, uint64_t b, int remainder) {
    if (b == 0) return 0;
    return remainder ? a % b : a / b;
}
static inline mk_u128 mk_w_shr(mk_u128 x, uint64_t k, int is_signed) {
    k &= 127U;
    if (!is_signed) return x >> k;
    mk_u128 sign = (mk_u128)1 << 127;
    /* x ^ sign biases the value by 2^127, a multiple of 2^k (see mk_i_shr). */
    return ((x ^ sign) >> k) - (sign >> k);
}

static uint8_t eq_mk_a4_uint64_t(const mk_a4_uint64_t *a, const mk_a4_uint64_t *b) {
    for (size_t i = 0; i < 4; i += 2) {
        uint64_t diff = 0;
        for (size_t j = 0; j < 2; ++j) {
            diff |= a->data[i + j] ^ b->data[i + j];
        }
        if (diff) return 0;
    }
    return 1;
}


static mk_unit mk_fn5(void) {
    return (mk_unit){0};
}
static mk_s0 mk_fn6(mk_slice_uint8_t *v0) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    MK_UNUSED_LOCAL mk_a32_uint8_t v1, v4;
    MK_UNUSED_LOCAL mk_a64_uint8_t v5, v6;
    MK_UNUSED_LOCAL mk_s0 v19;
    MK_UNUSED_LOCAL mk_s4 v17, v18;
    MK_UNUSED_LOCAL uint64_t v2, v7, v11, v13, v15, v16;
    MK_UNUSED_LOCAL uint8_t v3, v8, v9, v10, v12, v14;
    v1 = (mk_a32_uint8_t){ .data = { UINT64_C(227), UINT64_C(176), UINT64_C(196), UINT64_C(66), UINT64_C(152), UINT64_C(252), UINT64_C(28), UINT64_C(20), UINT64_C(154), UINT64_C(251), UINT64_C(244), UINT64_C(200), UINT64_C(153), UINT64_C(111), UINT64_C(185), UINT64_C(36), UINT64_C(39), UINT64_C(174), UINT64_C(65), UINT64_C(228), UINT64_C(100), UINT64_C(155), UINT64_C(147), UINT64_C(76), UINT64_C(164), UINT64_C(149), UINT64_C(153), UINT64_C(27), UINT64_C(120), UINT64_C(82), UINT64_C(184), UINT64_C(85) } };
    v2 = ((*v0)).len;
    v3 = ((uint64_t)(v2) > (uint64_t)(UINT64_C(64)));
    if (v3) {
        v4 = mk_fn45(&((*v0)));
        v1 = v4;
    }
    for (size_t i = 0; i < 64; ++i) {
        v5.data[i] = UINT64_C(0);
    }
    for (size_t i = 0; i < 64; ++i) {
        v6.data[i] = UINT64_C(0);
    }
    v7 = UINT64_C(0);
    for (;;) {
        v8 = ((uint64_t)(v7) < (uint64_t)(UINT64_C(64)));
        if (!(v8)) break;
        v9 = mk_fn12(&((*v0)), &(v1), v7);
        v10 = v9;
        v11 = (v7) % UINT64_C(64);
        v12 = mk_i_narrow((uint64_t)(v10) ^ (uint64_t)(UINT64_C(54)), 8);
        v5.data[v11] = v12;
        v13 = (v7) % UINT64_C(64);
        v14 = mk_i_narrow((uint64_t)(v10) ^ (uint64_t)(UINT64_C(92)), 8);
        v6.data[v13] = v14;
        v15 = v7;
        v16 = mk_i_narrow((uint64_t)(v15) + (uint64_t)(UINT64_C(1)), 64);
        v7 = v16;
    }
    v17 = mk_fn41();
    v18 = v17;
    (void)mk_fn43(&(v18), &(mk_slice_uint8_t){ .data = v5.data, .len = UINT64_C(64) });
    v19 = (mk_s0){ v18, v6 };
    return v19;
}
static mk_unit mk_fn7(mk_s0 *restrict v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    (void)mk_fn43(&((*v0).f0), &((*v1)));
    return (mk_unit){0};
}
static mk_a32_uint8_t mk_fn8(mk_s0 *v0) {
    (void)&v0;
    mk_a32_uint8_t v1;
    (void)&v1;
    mk_a32_uint8_t v2;
    (void)&v2;
    mk_s4 v3;
    (void)&v3;
    mk_s4 v4;
    (void)&v4;
    mk_a32_uint8_t v5;
    (void)&v5;
    v1 = mk_fn44(&((*v0).f0));
    v2 = v1;
    v3 = mk_fn41();
    v4 = v3;
    (void)mk_fn43(&(v4), &(mk_slice_uint8_t){ .data = (*v0).f1.data, .len = UINT64_C(64) });
    (void)mk_fn43(&(v4), &(mk_slice_uint8_t){ .data = v2.data, .len = UINT64_C(32) });
    v5 = mk_fn44(&(v4));
    return v5;
}
static mk_a32_uint8_t mk_fn9(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    mk_s0 v2;
    (void)&v2;
    mk_s0 v3;
    (void)&v3;
    mk_a32_uint8_t v4;
    (void)&v4;
    v2 = mk_fn6(&((*v0)));
    v3 = v2;
    (void)mk_fn7(&(v3), &((*v1)));
    v4 = mk_fn8(&(v3));
    return v4;
}
static uint8_t mk_fn10(mk_s0 *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    mk_a32_uint8_t v2;
    (void)&v2;
    mk_a32_uint8_t v3;
    (void)&v3;
    uint8_t v4;
    (void)&v4;
    v2 = mk_fn8(&((*v0)));
    v3 = v2;
    v4 = mk_fn11(&(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(32) }, &((*v1)));
    return v4;
}
static uint8_t mk_fn11(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL uint64_t v2, v3, v5, v6, v7, v9, v11, v13, v14, v15, v16;
    MK_UNUSED_LOCAL uint8_t v4, v8, v10, v12, v17;
    v2 = ((*v0)).len;
    v3 = ((*v1)).len;
    v4 = !(((v2) == (v3)));
    if (v4) {
        return 0;
    }
    v5 = UINT64_C(0);
    v6 = UINT64_C(0);
    if (v0->len <= v1->len) {
        for (;;) {
            v7 = ((*v0)).len;
            v8 = ((uint64_t)(v6) < (uint64_t)(v7));
            if (!(v8)) break;
            v9 = v6;
            v10 = (*v0).data[v9];
            v11 = v6;
            v12 = (*v1).data[v11];
            v13 = mk_fn13(v10, v12);
            v14 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(v13), 64);
            v5 = v14;
            v15 = v6;
            v16 = mk_i_narrow((uint64_t)(v15) + (uint64_t)(UINT64_C(1)), 64);
            v6 = v16;
        }
    }
    else {
        for (;;) {
            v7 = ((*v0)).len;
            v8 = ((uint64_t)(v6) < (uint64_t)(v7));
            if (!(v8)) break;
            v9 = ((v6) < ((*v0)).len ? (v6) : (v6) % (((*v0)).len + (((*v0)).len == 0)));
            v10 = (*v0).data[v9];
            v11 = ((v6) < ((*v1)).len ? (v6) : (v6) % (((*v1)).len + (((*v1)).len == 0)));
            v12 = (*v1).data[v11];
            v13 = mk_fn13(v10, v12);
            v14 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(v13), 64);
            v5 = v14;
            v15 = v6;
            v16 = mk_i_narrow((uint64_t)(v15) + (uint64_t)(UINT64_C(1)), 64);
            v6 = v16;
        }
    }
    v17 = ((v5) == (UINT64_C(0)));
    return v17;
}
static uint8_t mk_fn12(mk_slice_uint8_t *v0, mk_a32_uint8_t *v1, uint64_t v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL uint64_t v3, v8, v9, v12;
    MK_UNUSED_LOCAL uint8_t v4, v5, v6, v7, v10, v11;
    v3 = ((*v0)).len;
    v4 = ((uint64_t)(v3) > (uint64_t)(UINT64_C(64)));
    if (v4) {
        v6 = ((uint64_t)(v2) < (uint64_t)(UINT64_C(32)));
        if (v6) {
            v8 = (v2) % UINT64_C(32);
            v7 = (*v1).data[v8];
        }
        else {
            v7 = UINT64_C(0);
        }
        v5 = v7;
    }
    else {
        v9 = ((*v0)).len;
        v10 = ((uint64_t)(v2) < (uint64_t)(v9));
        if (v10) {
            v12 = ((v2) < ((*v0)).len ? (v2) : (v2) % (((*v0)).len + (((*v0)).len == 0)));
            v11 = (*v0).data[v12];
        }
        else {
            v11 = UINT64_C(0);
        }
        v5 = v11;
    }
    return v5;
}
static uint64_t mk_fn13(uint8_t v0, uint8_t v1) {
    (void)&v0;
    (void)&v1;
    uint64_t v2;
    (void)&v2;
    uint64_t v3;
    (void)&v3;
    uint64_t v4;
    (void)&v4;
    uint64_t v5;
    (void)&v5;
    uint64_t v6;
    (void)&v6;
    uint64_t v7;
    (void)&v7;
    uint64_t v8;
    (void)&v8;
    v2 = mk_i_narrow((uint64_t)(v0), 64);
    v3 = mk_i_narrow((uint64_t)(v2) + (uint64_t)(UINT64_C(256)), 64);
    v4 = mk_i_narrow((uint64_t)(v1), 64);
    v5 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(v4), 64);
    v6 = mk_i_udivrem(v5, UINT64_C(256), 1);
    v7 = mk_i_narrow((uint64_t)(v6) + (uint64_t)(UINT64_C(255)), 64);
    v8 = mk_i_udivrem(v7, UINT64_C(256), 0);
    return v8;
}
static mk_unit mk_fn14(void) {
    MK_UNUSED_LOCAL mk_a131_uint8_t v0;
    MK_UNUSED_LOCAL mk_a32_uint8_t v2, v3;
    MK_UNUSED_LOCAL mk_a54_uint8_t v1;
    MK_UNUSED_LOCAL mk_s0 v4, v5;
    MK_UNUSED_LOCAL uint8_t v6, v7;
    for (size_t i = 0; i < 131; ++i) {
        v0.data[i] = UINT64_C(170);
    }
    v1 = (mk_a54_uint8_t){ .data = { UINT64_C(84), UINT64_C(101), UINT64_C(115), UINT64_C(116), UINT64_C(32), UINT64_C(85), UINT64_C(115), UINT64_C(105), UINT64_C(110), UINT64_C(103), UINT64_C(32), UINT64_C(76), UINT64_C(97), UINT64_C(114), UINT64_C(103), UINT64_C(101), UINT64_C(114), UINT64_C(32), UINT64_C(84), UINT64_C(104), UINT64_C(97), UINT64_C(110), UINT64_C(32), UINT64_C(66), UINT64_C(108), UINT64_C(111), UINT64_C(99), UINT64_C(107), UINT64_C(45), UINT64_C(83), UINT64_C(105), UINT64_C(122), UINT64_C(101), UINT64_C(32), UINT64_C(75), UINT64_C(101), UINT64_C(121), UINT64_C(32), UINT64_C(45), UINT64_C(32), UINT64_C(72), UINT64_C(97), UINT64_C(115), UINT64_C(104), UINT64_C(32), UINT64_C(75), UINT64_C(101), UINT64_C(121), UINT64_C(32), UINT64_C(70), UINT64_C(105), UINT64_C(114), UINT64_C(115), UINT64_C(116) } };
    v2 = mk_fn9(&(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(131) }, &(mk_slice_uint8_t){ .data = v1.data, .len = UINT64_C(54) });
    v3 = v2;
    v4 = mk_fn6(&(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(131) });
    v5 = v4;
    (void)mk_fn7(&(v5), &(mk_slice_uint8_t){ .data = v1.data, .len = UINT64_C(54) });
    v6 = mk_fn10(&(v5), &(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(32) });
    v7 = v6;
    return (mk_unit){0};
}
static mk_unit mk_fn15(void) {
    MK_UNUSED_LOCAL mk_a20_uint8_t v0;
    MK_UNUSED_LOCAL mk_a31_uint8_t v15;
    MK_UNUSED_LOCAL mk_a32_uint8_t v4, v5, v8;
    MK_UNUSED_LOCAL mk_a8_uint8_t v1;
    MK_UNUSED_LOCAL mk_s0 v2, v3;
    MK_UNUSED_LOCAL uint64_t v9, v10;
    MK_UNUSED_LOCAL uint8_t v6, v7, v11, v12, v13, v14, v16, v17;
    for (size_t i = 0; i < 20; ++i) {
        v0.data[i] = UINT64_C(11);
    }
    v1 = (mk_a8_uint8_t){ .data = { UINT64_C(72), UINT64_C(105), UINT64_C(32), UINT64_C(84), UINT64_C(104), UINT64_C(101), UINT64_C(114), UINT64_C(101) } };
    v2 = mk_fn6(&(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(20) });
    v3 = v2;
    (void)mk_fn7(&(v3), &(mk_slice_uint8_t){ .data = v1.data, .len = UINT64_C(8) });
    v4 = mk_fn8(&(v3));
    v5 = v4;
    v6 = mk_fn10(&(v3), &(mk_slice_uint8_t){ .data = v5.data, .len = UINT64_C(32) });
    v7 = v6;
    v8 = v5;
    v9 = (UINT64_C(31)) % UINT64_C(32);
    v10 = (UINT64_C(31)) % UINT64_C(32);
    v11 = v8.data[v10];
    v12 = mk_i_narrow((uint64_t)(v11) + (uint64_t)(UINT64_C(1)), 8);
    v8.data[v9] = v12;
    v13 = mk_fn10(&(v3), &(mk_slice_uint8_t){ .data = v8.data, .len = UINT64_C(32) });
    v14 = v13;
    for (size_t i = 0; i < 31; ++i) {
        v15.data[i] = UINT64_C(0);
    }
    v16 = mk_fn10(&(v3), &(mk_slice_uint8_t){ .data = v15.data, .len = UINT64_C(31) });
    v17 = v16;
    return (mk_unit){0};
}
static mk_s1 mk_fn16(mk_slice_uint8_t *v0) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    MK_UNUSED_LOCAL mk_a20_uint8_t v1, v4;
    MK_UNUSED_LOCAL mk_a64_uint8_t v5, v6;
    MK_UNUSED_LOCAL mk_s1 v19;
    MK_UNUSED_LOCAL mk_s3 v17, v18;
    MK_UNUSED_LOCAL uint64_t v2, v7, v11, v13, v15, v16;
    MK_UNUSED_LOCAL uint8_t v3, v8, v9, v10, v12, v14;
    v1 = (mk_a20_uint8_t){ .data = { UINT64_C(218), UINT64_C(57), UINT64_C(163), UINT64_C(238), UINT64_C(94), UINT64_C(107), UINT64_C(75), UINT64_C(13), UINT64_C(50), UINT64_C(85), UINT64_C(191), UINT64_C(239), UINT64_C(149), UINT64_C(96), UINT64_C(24), UINT64_C(144), UINT64_C(175), UINT64_C(216), UINT64_C(7), UINT64_C(9) } };
    v2 = ((*v0)).len;
    v3 = ((uint64_t)(v2) > (uint64_t)(UINT64_C(64)));
    if (v3) {
        v4 = mk_fn33(&((*v0)));
        v1 = v4;
    }
    for (size_t i = 0; i < 64; ++i) {
        v5.data[i] = UINT64_C(0);
    }
    for (size_t i = 0; i < 64; ++i) {
        v6.data[i] = UINT64_C(0);
    }
    v7 = UINT64_C(0);
    for (;;) {
        v8 = ((uint64_t)(v7) < (uint64_t)(UINT64_C(64)));
        if (!(v8)) break;
        v9 = mk_fn21(&((*v0)), &(v1), v7);
        v10 = v9;
        v11 = (v7) % UINT64_C(64);
        v12 = mk_i_narrow((uint64_t)(v10) ^ (uint64_t)(UINT64_C(54)), 8);
        v5.data[v11] = v12;
        v13 = (v7) % UINT64_C(64);
        v14 = mk_i_narrow((uint64_t)(v10) ^ (uint64_t)(UINT64_C(92)), 8);
        v6.data[v13] = v14;
        v15 = v7;
        v16 = mk_i_narrow((uint64_t)(v15) + (uint64_t)(UINT64_C(1)), 64);
        v7 = v16;
    }
    v17 = mk_fn30();
    v18 = v17;
    (void)mk_fn31(&(v18), &(mk_slice_uint8_t){ .data = v5.data, .len = UINT64_C(64) });
    v19 = (mk_s1){ v18, v6 };
    return v19;
}
static mk_unit mk_fn17(mk_s1 *restrict v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    (void)mk_fn31(&((*v0).f0), &((*v1)));
    return (mk_unit){0};
}
static mk_a20_uint8_t mk_fn18(mk_s1 *v0) {
    (void)&v0;
    mk_a20_uint8_t v1;
    (void)&v1;
    mk_a20_uint8_t v2;
    (void)&v2;
    mk_s3 v3;
    (void)&v3;
    mk_s3 v4;
    (void)&v4;
    mk_a20_uint8_t v5;
    (void)&v5;
    v1 = mk_fn32(&((*v0).f0));
    v2 = v1;
    v3 = mk_fn30();
    v4 = v3;
    (void)mk_fn31(&(v4), &(mk_slice_uint8_t){ .data = (*v0).f1.data, .len = UINT64_C(64) });
    (void)mk_fn31(&(v4), &(mk_slice_uint8_t){ .data = v2.data, .len = UINT64_C(20) });
    v5 = mk_fn32(&(v4));
    return v5;
}
static mk_a20_uint8_t mk_fn19(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    mk_s1 v2;
    (void)&v2;
    mk_s1 v3;
    (void)&v3;
    mk_a20_uint8_t v4;
    (void)&v4;
    v2 = mk_fn16(&((*v0)));
    v3 = v2;
    (void)mk_fn17(&(v3), &((*v1)));
    v4 = mk_fn18(&(v3));
    return v4;
}
static uint8_t mk_fn20(mk_s1 *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    mk_a20_uint8_t v2;
    (void)&v2;
    mk_a20_uint8_t v3;
    (void)&v3;
    uint8_t v4;
    (void)&v4;
    v2 = mk_fn18(&((*v0)));
    v3 = v2;
    v4 = mk_fn11(&(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(20) }, &((*v1)));
    return v4;
}
static uint8_t mk_fn21(mk_slice_uint8_t *v0, mk_a20_uint8_t *v1, uint64_t v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL uint64_t v3, v8, v9, v12;
    MK_UNUSED_LOCAL uint8_t v4, v5, v6, v7, v10, v11;
    v3 = ((*v0)).len;
    v4 = ((uint64_t)(v3) > (uint64_t)(UINT64_C(64)));
    if (v4) {
        v6 = ((uint64_t)(v2) < (uint64_t)(UINT64_C(20)));
        if (v6) {
            v8 = (v2) % UINT64_C(20);
            v7 = (*v1).data[v8];
        }
        else {
            v7 = UINT64_C(0);
        }
        v5 = v7;
    }
    else {
        v9 = ((*v0)).len;
        v10 = ((uint64_t)(v2) < (uint64_t)(v9));
        if (v10) {
            v12 = ((v2) < ((*v0)).len ? (v2) : (v2) % (((*v0)).len + (((*v0)).len == 0)));
            v11 = (*v0).data[v12];
        }
        else {
            v11 = UINT64_C(0);
        }
        v5 = v11;
    }
    return v5;
}
static mk_unit mk_fn22(void) {
    MK_UNUSED_LOCAL mk_a19_uint8_t v15;
    MK_UNUSED_LOCAL mk_a20_uint8_t v0, v2, v3, v8;
    MK_UNUSED_LOCAL mk_a8_uint8_t v1;
    MK_UNUSED_LOCAL mk_s1 v4, v5;
    MK_UNUSED_LOCAL uint64_t v9, v10;
    MK_UNUSED_LOCAL uint8_t v6, v7, v11, v12, v13, v14, v16, v17;
    v0 = (mk_a20_uint8_t){ .data = { UINT64_C(49), UINT64_C(50), UINT64_C(51), UINT64_C(52), UINT64_C(53), UINT64_C(54), UINT64_C(55), UINT64_C(56), UINT64_C(57), UINT64_C(48), UINT64_C(49), UINT64_C(50), UINT64_C(51), UINT64_C(52), UINT64_C(53), UINT64_C(54), UINT64_C(55), UINT64_C(56), UINT64_C(57), UINT64_C(48) } };
    v1 = (mk_a8_uint8_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(1) } };
    v2 = mk_fn19(&(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(20) }, &(mk_slice_uint8_t){ .data = v1.data, .len = UINT64_C(8) });
    v3 = v2;
    v4 = mk_fn16(&(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(20) });
    v5 = v4;
    (void)mk_fn17(&(v5), &(mk_slice_uint8_t){ .data = v1.data, .len = UINT64_C(8) });
    v6 = mk_fn20(&(v5), &(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(20) });
    v7 = v6;
    v8 = v3;
    v9 = (UINT64_C(19)) % UINT64_C(20);
    v10 = (UINT64_C(19)) % UINT64_C(20);
    v11 = v8.data[v10];
    v12 = mk_i_narrow((uint64_t)(v11) + (uint64_t)(UINT64_C(1)), 8);
    v8.data[v9] = v12;
    v13 = mk_fn20(&(v5), &(mk_slice_uint8_t){ .data = v8.data, .len = UINT64_C(20) });
    v14 = v13;
    for (size_t i = 0; i < 19; ++i) {
        v15.data[i] = UINT64_C(0);
    }
    v16 = mk_fn20(&(v5), &(mk_slice_uint8_t){ .data = v15.data, .len = UINT64_C(19) });
    v17 = v16;
    return (mk_unit){0};
}
static mk_s2 mk_fn23(mk_slice_uint8_t *v0) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    MK_UNUSED_LOCAL mk_a128_uint8_t v8, v9;
    MK_UNUSED_LOCAL mk_a64_uint8_t v1, v7;
    MK_UNUSED_LOCAL mk_e5 v4, v20;
    MK_UNUSED_LOCAL mk_s2 v23;
    MK_UNUSED_LOCAL mk_s6 v5, v6, v21, v22;
    MK_UNUSED_LOCAL uint64_t v2, v10, v14, v16, v18, v19;
    MK_UNUSED_LOCAL uint8_t v3, v11, v12, v13, v15, v17;
    v1 = (mk_a64_uint8_t){ .data = { UINT64_C(207), UINT64_C(131), UINT64_C(225), UINT64_C(53), UINT64_C(126), UINT64_C(239), UINT64_C(184), UINT64_C(189), UINT64_C(241), UINT64_C(84), UINT64_C(40), UINT64_C(80), UINT64_C(214), UINT64_C(109), UINT64_C(128), UINT64_C(7), UINT64_C(214), UINT64_C(32), UINT64_C(228), UINT64_C(5), UINT64_C(11), UINT64_C(87), UINT64_C(21), UINT64_C(220), UINT64_C(131), UINT64_C(244), UINT64_C(169), UINT64_C(33), UINT64_C(211), UINT64_C(108), UINT64_C(233), UINT64_C(206), UINT64_C(71), UINT64_C(208), UINT64_C(209), UINT64_C(60), UINT64_C(93), UINT64_C(133), UINT64_C(242), UINT64_C(176), UINT64_C(255), UINT64_C(131), UINT64_C(24), UINT64_C(210), UINT64_C(135), UINT64_C(126), UINT64_C(236), UINT64_C(47), UINT64_C(99), UINT64_C(185), UINT64_C(49), UINT64_C(189), UINT64_C(71), UINT64_C(65), UINT64_C(122), UINT64_C(129), UINT64_C(165), UINT64_C(56), UINT64_C(50), UINT64_C(122), UINT64_C(249), UINT64_C(39), UINT64_C(218), UINT64_C(62) } };
    v2 = ((*v0)).len;
    v3 = ((uint64_t)(v2) > (uint64_t)(UINT64_C(128)));
    if (v3) {
        v4 = (mk_e5){ .tag = UINT32_C(1) };
        v5 = mk_fn53(v4);
        v6 = v5;
        (void)mk_fn55(&(v6), &((*v0)));
        v7 = mk_fn57(&(v6));
        v1 = v7;
    }
    for (size_t i = 0; i < 128; ++i) {
        v8.data[i] = UINT64_C(0);
    }
    for (size_t i = 0; i < 128; ++i) {
        v9.data[i] = UINT64_C(0);
    }
    v10 = UINT64_C(0);
    for (;;) {
        v11 = ((uint64_t)(v10) < (uint64_t)(UINT64_C(128)));
        if (!(v11)) break;
        v12 = mk_fn28(&((*v0)), &(v1), v10);
        v13 = v12;
        v14 = (v10) % UINT64_C(128);
        v15 = mk_i_narrow((uint64_t)(v13) ^ (uint64_t)(UINT64_C(54)), 8);
        v8.data[v14] = v15;
        v16 = (v10) % UINT64_C(128);
        v17 = mk_i_narrow((uint64_t)(v13) ^ (uint64_t)(UINT64_C(92)), 8);
        v9.data[v16] = v17;
        v18 = v10;
        v19 = mk_i_narrow((uint64_t)(v18) + (uint64_t)(UINT64_C(1)), 64);
        v10 = v19;
    }
    v20 = (mk_e5){ .tag = UINT32_C(1) };
    v21 = mk_fn53(v20);
    v22 = v21;
    (void)mk_fn55(&(v22), &(mk_slice_uint8_t){ .data = v8.data, .len = UINT64_C(128) });
    v23 = (mk_s2){ v22, v9 };
    return v23;
}
static mk_unit mk_fn24(mk_s2 *restrict v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    (void)mk_fn55(&((*v0).f0), &((*v1)));
    return (mk_unit){0};
}
static mk_a64_uint8_t mk_fn25(mk_s2 *v0) {
    (void)&v0;
    mk_a64_uint8_t v1;
    (void)&v1;
    mk_a64_uint8_t v2;
    (void)&v2;
    mk_e5 v3;
    (void)&v3;
    mk_s6 v4;
    (void)&v4;
    mk_s6 v5;
    (void)&v5;
    mk_a64_uint8_t v6;
    (void)&v6;
    v1 = mk_fn57(&((*v0).f0));
    v2 = v1;
    v3 = (mk_e5){ .tag = UINT32_C(1) };
    v4 = mk_fn53(v3);
    v5 = v4;
    (void)mk_fn55(&(v5), &(mk_slice_uint8_t){ .data = (*v0).f1.data, .len = UINT64_C(128) });
    (void)mk_fn55(&(v5), &(mk_slice_uint8_t){ .data = v2.data, .len = UINT64_C(64) });
    v6 = mk_fn57(&(v5));
    return v6;
}
static mk_a64_uint8_t mk_fn26(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    mk_s2 v2;
    (void)&v2;
    mk_s2 v3;
    (void)&v3;
    mk_a64_uint8_t v4;
    (void)&v4;
    v2 = mk_fn23(&((*v0)));
    v3 = v2;
    (void)mk_fn24(&(v3), &((*v1)));
    v4 = mk_fn25(&(v3));
    return v4;
}
static uint8_t mk_fn27(mk_s2 *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    mk_a64_uint8_t v2;
    (void)&v2;
    mk_a64_uint8_t v3;
    (void)&v3;
    uint8_t v4;
    (void)&v4;
    v2 = mk_fn25(&((*v0)));
    v3 = v2;
    v4 = mk_fn11(&(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(64) }, &((*v1)));
    return v4;
}
static uint8_t mk_fn28(mk_slice_uint8_t *v0, mk_a64_uint8_t *v1, uint64_t v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL uint64_t v3, v8, v9, v12;
    MK_UNUSED_LOCAL uint8_t v4, v5, v6, v7, v10, v11;
    v3 = ((*v0)).len;
    v4 = ((uint64_t)(v3) > (uint64_t)(UINT64_C(128)));
    if (v4) {
        v6 = ((uint64_t)(v2) < (uint64_t)(UINT64_C(64)));
        if (v6) {
            v8 = (v2) % UINT64_C(64);
            v7 = (*v1).data[v8];
        }
        else {
            v7 = UINT64_C(0);
        }
        v5 = v7;
    }
    else {
        v9 = ((*v0)).len;
        v10 = ((uint64_t)(v2) < (uint64_t)(v9));
        if (v10) {
            v12 = ((v2) < ((*v0)).len ? (v2) : (v2) % (((*v0)).len + (((*v0)).len == 0)));
            v11 = (*v0).data[v12];
        }
        else {
            v11 = UINT64_C(0);
        }
        v5 = v11;
    }
    return v5;
}
static mk_unit mk_fn29(void) {
    MK_UNUSED_LOCAL mk_a131_uint8_t v0;
    MK_UNUSED_LOCAL mk_a54_uint8_t v1;
    MK_UNUSED_LOCAL mk_a63_uint8_t v15;
    MK_UNUSED_LOCAL mk_a64_uint8_t v2, v3, v8;
    MK_UNUSED_LOCAL mk_s2 v4, v5;
    MK_UNUSED_LOCAL uint64_t v9, v10;
    MK_UNUSED_LOCAL uint8_t v6, v7, v11, v12, v13, v14, v16, v17;
    for (size_t i = 0; i < 131; ++i) {
        v0.data[i] = UINT64_C(170);
    }
    v1 = (mk_a54_uint8_t){ .data = { UINT64_C(84), UINT64_C(101), UINT64_C(115), UINT64_C(116), UINT64_C(32), UINT64_C(85), UINT64_C(115), UINT64_C(105), UINT64_C(110), UINT64_C(103), UINT64_C(32), UINT64_C(76), UINT64_C(97), UINT64_C(114), UINT64_C(103), UINT64_C(101), UINT64_C(114), UINT64_C(32), UINT64_C(84), UINT64_C(104), UINT64_C(97), UINT64_C(110), UINT64_C(32), UINT64_C(66), UINT64_C(108), UINT64_C(111), UINT64_C(99), UINT64_C(107), UINT64_C(45), UINT64_C(83), UINT64_C(105), UINT64_C(122), UINT64_C(101), UINT64_C(32), UINT64_C(75), UINT64_C(101), UINT64_C(121), UINT64_C(32), UINT64_C(45), UINT64_C(32), UINT64_C(72), UINT64_C(97), UINT64_C(115), UINT64_C(104), UINT64_C(32), UINT64_C(75), UINT64_C(101), UINT64_C(121), UINT64_C(32), UINT64_C(70), UINT64_C(105), UINT64_C(114), UINT64_C(115), UINT64_C(116) } };
    v2 = mk_fn26(&(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(131) }, &(mk_slice_uint8_t){ .data = v1.data, .len = UINT64_C(54) });
    v3 = v2;
    v4 = mk_fn23(&(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(131) });
    v5 = v4;
    (void)mk_fn24(&(v5), &(mk_slice_uint8_t){ .data = v1.data, .len = UINT64_C(54) });
    v6 = mk_fn27(&(v5), &(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(64) });
    v7 = v6;
    v8 = v3;
    v9 = (UINT64_C(63)) % UINT64_C(64);
    v10 = (UINT64_C(63)) % UINT64_C(64);
    v11 = v8.data[v10];
    v12 = mk_i_narrow((uint64_t)(v11) + (uint64_t)(UINT64_C(1)), 8);
    v8.data[v9] = v12;
    v13 = mk_fn27(&(v5), &(mk_slice_uint8_t){ .data = v8.data, .len = UINT64_C(64) });
    v14 = v13;
    for (size_t i = 0; i < 63; ++i) {
        v15.data[i] = UINT64_C(0);
    }
    v16 = mk_fn27(&(v5), &(mk_slice_uint8_t){ .data = v15.data, .len = UINT64_C(63) });
    v17 = v16;
    return (mk_unit){0};
}
static mk_s3 mk_fn30(void) {
    mk_a5_uint32_t v0;
    (void)&v0;
    mk_a64_uint8_t v1;
    (void)&v1;
    mk_s3 v2;
    (void)&v2;
    v0 = (mk_a5_uint32_t){ .data = { UINT64_C(1732584193), UINT64_C(4023233417), UINT64_C(2562383102), UINT64_C(271733878), UINT64_C(3285377520) } };
    v1 = (mk_a64_uint8_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v2 = (mk_s3){ v0, v1, UINT64_C(0) };
    return v2;
}
static mk_unit mk_fn31(mk_s3 *restrict v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a5_uint32_t v6;
    MK_UNUSED_LOCAL mk_a64_uint8_t v7;
    MK_UNUSED_LOCAL uint64_t v2, v3, v4, v5, v8, v9, v10, v11, v12, v14, v15, v17, v18, v20, v21;
    MK_UNUSED_LOCAL uint8_t v13, v16, v19;
    v2 = (*v0).f2;
    v3 = ((*v1)).len;
    v4 = mk_i_narrow((uint64_t)(v3), 64);
    v5 = mk_i_narrow((uint64_t)(v2) + (uint64_t)(v4), 64);
    v6 = (*v0).f0;
    v7 = (*v0).f1;
    v8 = (*v0).f2;
    v9 = mk_i_udivrem(v8, UINT64_C(64), 1);
    v10 = mk_i_narrow((uint64_t)(v9), 64);
    v11 = UINT64_C(0);
    for (;;) {
        v12 = ((*v1)).len;
        v13 = ((uint64_t)(v11) < (uint64_t)(v12));
        if (!(v13)) break;
        v14 = (v10) % UINT64_C(64);
        v15 = v11;
        v16 = (*v1).data[v15];
        v7.data[v14] = v16;
        v17 = v10;
        v18 = mk_i_narrow((uint64_t)(v17) + (uint64_t)(UINT64_C(1)), 64);
        v10 = v18;
        v19 = ((v10) == (UINT64_C(64)));
        if (v19) {
            (void)mk_fn35(&(v6), &(v7));
            v10 = UINT64_C(0);
        }
        v20 = v11;
        v21 = mk_i_narrow((uint64_t)(v20) + (uint64_t)(UINT64_C(1)), 64);
        v11 = v21;
    }
    (*v0).f0 = v6;
    (*v0).f1 = v7;
    (*v0).f2 = v5;
    return (mk_unit){0};
}
static mk_a20_uint8_t mk_fn32(mk_s3 *v0) {
    (void)&v0;
    MK_UNUSED_LOCAL mk_a20_uint8_t v12;
    MK_UNUSED_LOCAL mk_a5_uint32_t v1;
    MK_UNUSED_LOCAL mk_a64_uint8_t v2, v9;
    MK_UNUSED_LOCAL uint32_t v16, v17, v18, v22, v23;
    MK_UNUSED_LOCAL uint64_t v3, v4, v5, v6, v7, v10, v11, v13, v15, v19, v20, v21, v25, v26;
    MK_UNUSED_LOCAL uint8_t v8, v14, v24;
    v1 = (*v0).f0;
    v2 = (*v0).f1;
    v3 = (*v0).f2;
    v4 = mk_i_udivrem(v3, UINT64_C(64), 1);
    v5 = mk_i_narrow((uint64_t)(v4), 64);
    v6 = (v5) % UINT64_C(64);
    v2.data[v6] = UINT64_C(128);
    v7 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
    (void)mk_fn36(&(v2), v7);
    v8 = ((uint64_t)(v5) >= (uint64_t)(UINT64_C(56)));
    if (v8) {
        (void)mk_fn35(&(v1), &(v2));
        for (size_t i = 0; i < 64; ++i) {
            v9.data[i] = UINT64_C(0);
        }
        v2 = v9;
    }
    v10 = (*v0).f2;
    v11 = mk_fn38(v10);
    (void)mk_fn37(&(v2), v11);
    (void)mk_fn35(&(v1), &(v2));
    for (size_t i = 0; i < 20; ++i) {
        v12.data[i] = UINT64_C(0);
    }
    v13 = UINT64_C(0);
    for (;;) {
        v14 = ((uint64_t)(v13) < (uint64_t)(UINT64_C(20)));
        if (!(v14)) break;
        v15 = mk_i_udivrem(v13, UINT64_C(4), 1);
        v16 = mk_i_narrow((uint64_t)(v15), 32);
        v17 = mk_i_narrow((uint64_t)(UINT64_C(3)) - (uint64_t)(v16), 32);
        v18 = mk_i_narrow((uint64_t)(v17) * (uint64_t)(UINT64_C(8)), 32);
        v19 = (v13) % UINT64_C(20);
        v20 = mk_i_udivrem(v13, UINT64_C(4), 0);
        v21 = (v20) % UINT64_C(5);
        v22 = v1.data[v21];
        v23 = mk_i_shr(v22, v18, 32, 0);
        v24 = mk_i_narrow((uint64_t)(v23), 8);
        v12.data[v19] = v24;
        v25 = v13;
        v26 = mk_i_narrow((uint64_t)(v25) + (uint64_t)(UINT64_C(1)), 64);
        v13 = v26;
    }
    return v12;
}
static mk_a20_uint8_t mk_fn33(mk_slice_uint8_t *v0) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    mk_s3 v1;
    (void)&v1;
    mk_s3 v2;
    (void)&v2;
    mk_a20_uint8_t v3;
    (void)&v3;
    v1 = mk_fn30();
    v2 = v1;
    (void)mk_fn31(&(v2), &((*v0)));
    v3 = mk_fn32(&(v2));
    return v3;
}
static uint32_t mk_fn34(uint32_t v0, uint32_t v1) {
    (void)&v0;
    (void)&v1;
    uint32_t v2;
    (void)&v2;
    uint32_t v3;
    (void)&v3;
    uint32_t v4;
    (void)&v4;
    uint32_t v5;
    (void)&v5;
    v2 = mk_i_narrow((uint64_t)(v0) << ((uint64_t)(v1) & 31U), 32);
    v3 = mk_i_narrow((uint64_t)(UINT64_C(32)) - (uint64_t)(v1), 32);
    v4 = mk_i_shr(v0, v3, 32, 0);
    v5 = mk_i_narrow((uint64_t)(v2) | (uint64_t)(v4), 32);
    return v5;
}
static mk_unit mk_fn35(mk_a5_uint32_t *restrict v0, mk_a64_uint8_t *v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a80_uint32_t v2;
    MK_UNUSED_LOCAL uint32_t v9, v10, v14, v15, v16, v20, v21, v22, v26, v27, v33, v36, v37, v40, v41, v44;
    MK_UNUSED_LOCAL uint32_t v45, v47, v51, v53, v55, v57, v59, v62, v63, v64, v65, v66, v68, v69, v70, v72;
    MK_UNUSED_LOCAL uint32_t v73, v74, v75, v76, v77, v78, v79, v80, v81, v82, v83, v85, v86, v87, v92, v93;
    MK_UNUSED_LOCAL uint32_t v96, v97, v100, v101, v104, v105, v108, v109;
    MK_UNUSED_LOCAL uint64_t v3, v5, v6, v7, v11, v12, v17, v18, v23, v24, v28, v29, v31, v32, v34, v35;
    MK_UNUSED_LOCAL uint64_t v38, v39, v42, v43, v46, v48, v49, v50, v52, v54, v56, v58, v84, v88, v89, v90;
    MK_UNUSED_LOCAL uint64_t v91, v94, v95, v98, v99, v102, v103, v106, v107;
    MK_UNUSED_LOCAL uint8_t v4, v8, v13, v19, v25, v30, v60, v61, v67, v71;
    for (size_t i = 0; i < 80; ++i) {
        v2.data[i] = UINT64_C(0);
    }
    v3 = UINT64_C(0);
    for (;;) {
        v4 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(16)));
        if (!(v4)) break;
        v5 = mk_i_narrow((uint64_t)(UINT64_C(4)) * (uint64_t)(v3), 64);
        v6 = (v3) % UINT64_C(80);
        v7 = (v5) % UINT64_C(64);
        v8 = (*v1).data[v7];
        v9 = mk_i_narrow((uint64_t)(v8), 32);
        v10 = mk_i_narrow((uint64_t)(v9) << ((uint64_t)(UINT64_C(24)) & 31U), 32);
        v11 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
        v12 = (v11) % UINT64_C(64);
        v13 = (*v1).data[v12];
        v14 = mk_i_narrow((uint64_t)(v13), 32);
        v15 = mk_i_narrow((uint64_t)(v14) << ((uint64_t)(UINT64_C(16)) & 31U), 32);
        v16 = mk_i_narrow((uint64_t)(v10) | (uint64_t)(v15), 32);
        v17 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(2)), 64);
        v18 = (v17) % UINT64_C(64);
        v19 = (*v1).data[v18];
        v20 = mk_i_narrow((uint64_t)(v19), 32);
        v21 = mk_i_narrow((uint64_t)(v20) << ((uint64_t)(UINT64_C(8)) & 31U), 32);
        v22 = mk_i_narrow((uint64_t)(v16) | (uint64_t)(v21), 32);
        v23 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(3)), 64);
        v24 = (v23) % UINT64_C(64);
        v25 = (*v1).data[v24];
        v26 = mk_i_narrow((uint64_t)(v25), 32);
        v27 = mk_i_narrow((uint64_t)(v22) | (uint64_t)(v26), 32);
        v2.data[v6] = v27;
        v28 = v3;
        v29 = mk_i_narrow((uint64_t)(v28) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v29;
    }
    for (;;) {
        v30 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(80)));
        if (!(v30)) break;
        v31 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(3)), 64);
        v32 = (v31) % UINT64_C(80);
        v33 = v2.data[v32];
        v34 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(8)), 64);
        v35 = (v34) % UINT64_C(80);
        v36 = v2.data[v35];
        v37 = mk_i_narrow((uint64_t)(v33) ^ (uint64_t)(v36), 32);
        v38 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(14)), 64);
        v39 = (v38) % UINT64_C(80);
        v40 = v2.data[v39];
        v41 = mk_i_narrow((uint64_t)(v37) ^ (uint64_t)(v40), 32);
        v42 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(16)), 64);
        v43 = (v42) % UINT64_C(80);
        v44 = v2.data[v43];
        v45 = mk_i_narrow((uint64_t)(v41) ^ (uint64_t)(v44), 32);
        v46 = (v3) % UINT64_C(80);
        v47 = mk_fn34(v45, UINT64_C(1));
        v2.data[v46] = v47;
        v48 = v3;
        v49 = mk_i_narrow((uint64_t)(v48) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v49;
    }
    v50 = (UINT64_C(0)) % UINT64_C(5);
    v51 = (*v0).data[v50];
    v52 = (UINT64_C(1)) % UINT64_C(5);
    v53 = (*v0).data[v52];
    v54 = (UINT64_C(2)) % UINT64_C(5);
    v55 = (*v0).data[v54];
    v56 = (UINT64_C(3)) % UINT64_C(5);
    v57 = (*v0).data[v56];
    v58 = (UINT64_C(4)) % UINT64_C(5);
    v59 = (*v0).data[v58];
    v3 = UINT64_C(0);
    for (;;) {
        v60 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(80)));
        if (!(v60)) break;
        v61 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(20)));
        if (v61) {
            v63 = mk_i_narrow((uint64_t)(v53) & (uint64_t)(v55), 32);
            v64 = mk_i_narrow(~(uint64_t)(v53), 32);
            v65 = mk_i_narrow((uint64_t)(v64) & (uint64_t)(v57), 32);
            v66 = mk_i_narrow((uint64_t)(v63) | (uint64_t)(v65), 32);
            v62 = (uint32_t)((0U + (uint32_t)(v66)) + (uint32_t)(UINT64_C(1518500249)));
        }
        else {
            v67 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(40)));
            if (v67) {
                v69 = mk_i_narrow((uint64_t)(v53) ^ (uint64_t)(v55), 32);
                v70 = mk_i_narrow((uint64_t)(v69) ^ (uint64_t)(v57), 32);
                v68 = (uint32_t)((0U + (uint32_t)(v70)) + (uint32_t)(UINT64_C(1859775393)));
            }
            else {
                v71 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(60)));
                if (v71) {
                    v73 = mk_i_narrow((uint64_t)(v53) & (uint64_t)(v55), 32);
                    v74 = mk_i_narrow((uint64_t)(v53) & (uint64_t)(v57), 32);
                    v75 = mk_i_narrow((uint64_t)(v53) & (uint64_t)(mk_i_narrow((uint64_t)(v55) | (uint64_t)(v57), 32)), 32);
                    v76 = mk_i_narrow((uint64_t)(v55) & (uint64_t)(v57), 32);
                    v77 = mk_i_narrow((uint64_t)(v75) | (uint64_t)(v76), 32);
                    v72 = (uint32_t)((0U + (uint32_t)(v77)) + (uint32_t)(UINT64_C(2400959708)));
                }
                else {
                    v78 = mk_i_narrow((uint64_t)(v53) ^ (uint64_t)(v55), 32);
                    v79 = mk_i_narrow((uint64_t)(v78) ^ (uint64_t)(v57), 32);
                    v72 = (uint32_t)((0U + (uint32_t)(v79)) + (uint32_t)(UINT64_C(3395469782)));
                }
                v68 = v72;
            }
            v62 = v68;
        }
        v80 = v62;
        v81 = mk_fn34(v51, UINT64_C(5));
        v82 = (uint32_t)((0U + (uint32_t)(v81)) + (uint32_t)(v80));
        v83 = (uint32_t)((0U + (uint32_t)(v82)) + (uint32_t)(v59));
        v84 = (v3) % UINT64_C(80);
        v85 = v2.data[v84];
        v86 = (uint32_t)((0U + (uint32_t)(v83)) + (uint32_t)(v85));
        v59 = v57;
        v57 = v55;
        v87 = mk_fn34(v53, UINT64_C(30));
        v55 = v87;
        v53 = v51;
        v51 = v86;
        v88 = v3;
        v89 = mk_i_narrow((uint64_t)(v88) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v89;
    }
    v90 = (UINT64_C(0)) % UINT64_C(5);
    v91 = (UINT64_C(0)) % UINT64_C(5);
    v92 = (*v0).data[v91];
    v93 = (uint32_t)((0U + (uint32_t)(v92)) + (uint32_t)(v51));
    (*v0).data[v90] = v93;
    v94 = (UINT64_C(1)) % UINT64_C(5);
    v95 = (UINT64_C(1)) % UINT64_C(5);
    v96 = (*v0).data[v95];
    v97 = (uint32_t)((0U + (uint32_t)(v96)) + (uint32_t)(v53));
    (*v0).data[v94] = v97;
    v98 = (UINT64_C(2)) % UINT64_C(5);
    v99 = (UINT64_C(2)) % UINT64_C(5);
    v100 = (*v0).data[v99];
    v101 = (uint32_t)((0U + (uint32_t)(v100)) + (uint32_t)(v55));
    (*v0).data[v98] = v101;
    v102 = (UINT64_C(3)) % UINT64_C(5);
    v103 = (UINT64_C(3)) % UINT64_C(5);
    v104 = (*v0).data[v103];
    v105 = (uint32_t)((0U + (uint32_t)(v104)) + (uint32_t)(v57));
    (*v0).data[v102] = v105;
    v106 = (UINT64_C(4)) % UINT64_C(5);
    v107 = (UINT64_C(4)) % UINT64_C(5);
    v108 = (*v0).data[v107];
    v109 = (uint32_t)((0U + (uint32_t)(v108)) + (uint32_t)(v59));
    (*v0).data[v106] = v109;
    return (mk_unit){0};
}
static mk_unit mk_fn36(mk_a64_uint8_t *restrict v0, uint64_t v1) {
    (void)&v0;
    (void)&v1;
    uint64_t v2;
    (void)&v2;
    uint8_t v3;
    (void)&v3;
    uint64_t v4;
    (void)&v4;
    uint64_t v5;
    (void)&v5;
    uint64_t v6;
    (void)&v6;
    v2 = v1;
    for (;;) {
        v3 = ((uint64_t)(v2) < (uint64_t)(UINT64_C(64)));
        if (!(v3)) break;
        v4 = (v2) % UINT64_C(64);
        (*v0).data[v4] = UINT64_C(0);
        v5 = v2;
        v6 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
        v2 = v6;
    }
    return (mk_unit){0};
}
static mk_unit mk_fn37(mk_a64_uint8_t *restrict v0, uint64_t v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL uint32_t v6, v7;
    MK_UNUSED_LOCAL uint64_t v2, v4, v5, v8, v10, v11;
    MK_UNUSED_LOCAL uint8_t v3, v9;
    v2 = UINT64_C(0);
    for (;;) {
        v3 = ((uint64_t)(v2) < (uint64_t)(UINT64_C(8)));
        if (!(v3)) break;
        v4 = mk_i_narrow((uint64_t)(UINT64_C(63)) - (uint64_t)(v2), 64);
        v5 = (v4) % UINT64_C(64);
        v6 = mk_i_narrow((uint64_t)(v2), 32);
        v7 = mk_i_narrow((uint64_t)(v6) * (uint64_t)(UINT64_C(8)), 32);
        v8 = mk_i_shr(v1, v7, 64, 0);
        v9 = mk_i_narrow((uint64_t)(v8), 8);
        (*v0).data[v5] = v9;
        v10 = v2;
        v11 = mk_i_narrow((uint64_t)(v10) + (uint64_t)(UINT64_C(1)), 64);
        v2 = v11;
    }
    return (mk_unit){0};
}
static uint64_t mk_fn38(uint64_t v0) {
    (void)&v0;
    uint64_t v1;
    (void)&v1;
    v1 = mk_i_narrow((uint64_t)(v0) * (uint64_t)(UINT64_C(8)), 64);
    return v1;
}
static mk_unit mk_fn39(void) {
    MK_UNUSED_LOCAL mk_a0_uint8_t v0;
    MK_UNUSED_LOCAL mk_a20_uint8_t v3, v4, v5, v6, v7, v8, v9, v10, v11;
    MK_UNUSED_LOCAL mk_a3_uint8_t v1;
    MK_UNUSED_LOCAL mk_a56_uint8_t v2;
    v0 = (mk_a0_uint8_t){0};
    v1 = (mk_a3_uint8_t){ .data = { UINT64_C(97), UINT64_C(98), UINT64_C(99) } };
    v2 = (mk_a56_uint8_t){ .data = { UINT64_C(97), UINT64_C(98), UINT64_C(99), UINT64_C(100), UINT64_C(98), UINT64_C(99), UINT64_C(100), UINT64_C(101), UINT64_C(99), UINT64_C(100), UINT64_C(101), UINT64_C(102), UINT64_C(100), UINT64_C(101), UINT64_C(102), UINT64_C(103), UINT64_C(101), UINT64_C(102), UINT64_C(103), UINT64_C(104), UINT64_C(102), UINT64_C(103), UINT64_C(104), UINT64_C(105), UINT64_C(103), UINT64_C(104), UINT64_C(105), UINT64_C(106), UINT64_C(104), UINT64_C(105), UINT64_C(106), UINT64_C(107), UINT64_C(105), UINT64_C(106), UINT64_C(107), UINT64_C(108), UINT64_C(106), UINT64_C(107), UINT64_C(108), UINT64_C(109), UINT64_C(107), UINT64_C(108), UINT64_C(109), UINT64_C(110), UINT64_C(108), UINT64_C(109), UINT64_C(110), UINT64_C(111), UINT64_C(109), UINT64_C(110), UINT64_C(111), UINT64_C(112), UINT64_C(110), UINT64_C(111), UINT64_C(112), UINT64_C(113) } };
    v3 = (mk_a20_uint8_t){ .data = { UINT64_C(218), UINT64_C(57), UINT64_C(163), UINT64_C(238), UINT64_C(94), UINT64_C(107), UINT64_C(75), UINT64_C(13), UINT64_C(50), UINT64_C(85), UINT64_C(191), UINT64_C(239), UINT64_C(149), UINT64_C(96), UINT64_C(24), UINT64_C(144), UINT64_C(175), UINT64_C(216), UINT64_C(7), UINT64_C(9) } };
    v4 = (mk_a20_uint8_t){ .data = { UINT64_C(169), UINT64_C(153), UINT64_C(62), UINT64_C(54), UINT64_C(71), UINT64_C(6), UINT64_C(129), UINT64_C(106), UINT64_C(186), UINT64_C(62), UINT64_C(37), UINT64_C(113), UINT64_C(120), UINT64_C(80), UINT64_C(194), UINT64_C(108), UINT64_C(156), UINT64_C(208), UINT64_C(216), UINT64_C(157) } };
    v5 = (mk_a20_uint8_t){ .data = { UINT64_C(132), UINT64_C(152), UINT64_C(62), UINT64_C(68), UINT64_C(28), UINT64_C(59), UINT64_C(210), UINT64_C(110), UINT64_C(186), UINT64_C(174), UINT64_C(74), UINT64_C(161), UINT64_C(249), UINT64_C(81), UINT64_C(41), UINT64_C(229), UINT64_C(229), UINT64_C(70), UINT64_C(112), UINT64_C(241) } };
    v6 = mk_fn33(&(mk_slice_uint8_t){ .data = &(uint8_t){0}, .len = UINT64_C(0) });
    v7 = v6;
    v8 = mk_fn33(&(mk_slice_uint8_t){ .data = v1.data, .len = UINT64_C(3) });
    v9 = v8;
    v10 = mk_fn33(&(mk_slice_uint8_t){ .data = v2.data, .len = UINT64_C(56) });
    v11 = v10;
    return (mk_unit){0};
}
static mk_unit mk_fn40(void) {
    MK_UNUSED_LOCAL mk_a20_uint8_t v2, v5, v6, v7, v8, v9, v10;
    MK_UNUSED_LOCAL mk_a24_uint8_t v0;
    MK_UNUSED_LOCAL mk_a36_uint8_t v1;
    MK_UNUSED_LOCAL mk_s3 v3, v4;
    v0 = (mk_a24_uint8_t){ .data = { UINT64_C(100), UINT64_C(71), UINT64_C(104), UINT64_C(108), UINT64_C(73), UINT64_C(72), UINT64_C(78), UINT64_C(104), UINT64_C(98), UINT64_C(88), UINT64_C(66), UINT64_C(115), UINT64_C(90), UINT64_C(83), UINT64_C(66), UINT64_C(117), UINT64_C(98), UINT64_C(50), UINT64_C(53), UINT64_C(106), UINT64_C(90), UINT64_C(81), UINT64_C(61), UINT64_C(61) } };
    v1 = (mk_a36_uint8_t){ .data = { UINT64_C(50), UINT64_C(53), UINT64_C(56), UINT64_C(69), UINT64_C(65), UINT64_C(70), UINT64_C(65), UINT64_C(53), UINT64_C(45), UINT64_C(69), UINT64_C(57), UINT64_C(49), UINT64_C(52), UINT64_C(45), UINT64_C(52), UINT64_C(55), UINT64_C(68), UINT64_C(65), UINT64_C(45), UINT64_C(57), UINT64_C(53), UINT64_C(67), UINT64_C(65), UINT64_C(45), UINT64_C(67), UINT64_C(53), UINT64_C(65), UINT64_C(66), UINT64_C(48), UINT64_C(68), UINT64_C(67), UINT64_C(56), UINT64_C(53), UINT64_C(66), UINT64_C(49), UINT64_C(49) } };
    v2 = (mk_a20_uint8_t){ .data = { UINT64_C(179), UINT64_C(122), UINT64_C(79), UINT64_C(44), UINT64_C(192), UINT64_C(98), UINT64_C(79), UINT64_C(22), UINT64_C(144), UINT64_C(246), UINT64_C(70), UINT64_C(6), UINT64_C(207), UINT64_C(56), UINT64_C(89), UINT64_C(69), UINT64_C(178), UINT64_C(190), UINT64_C(196), UINT64_C(234) } };
    v3 = mk_fn30();
    v4 = v3;
    (void)mk_fn31(&(v4), &(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(24) });
    v5 = mk_fn32(&(v4));
    v6 = v5;
    v7 = mk_fn33(&(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(24) });
    v8 = v7;
    (void)mk_fn31(&(v4), &(mk_slice_uint8_t){ .data = v1.data, .len = UINT64_C(36) });
    v9 = mk_fn32(&(v4));
    v10 = v9;
    return (mk_unit){0};
}
static mk_s4 mk_fn41(void) {
    mk_a8_uint32_t v0;
    (void)&v0;
    mk_a64_uint8_t v1;
    (void)&v1;
    mk_s4 v2;
    (void)&v2;
    v0 = (mk_a8_uint32_t){ .data = { UINT64_C(1779033703), UINT64_C(3144134277), UINT64_C(1013904242), UINT64_C(2773480762), UINT64_C(1359893119), UINT64_C(2600822924), UINT64_C(528734635), UINT64_C(1541459225) } };
    v1 = (mk_a64_uint8_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v2 = (mk_s4){ v0, v1, UINT64_C(0) };
    return v2;
}
static mk_unit mk_fn42(mk_a8_uint32_t *restrict v0, mk_a64_uint8_t *v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a64_uint32_t v2, v75;
    MK_UNUSED_LOCAL uint32_t v9, v10, v14, v15, v16, v20, v21, v22, v26, v27, v33, v36, v37, v38, v39, v40;
    MK_UNUSED_LOCAL uint32_t v41, v42, v43, v44, v45, v46, v50, v51, v54, v55, v56, v60, v62, v64, v66, v68;
    MK_UNUSED_LOCAL uint32_t v70, v72, v74, v77, v78, v79, v80, v81, v82, v83, v84, v85, v86, v87, v89, v90;
    MK_UNUSED_LOCAL uint32_t v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105, v106, v111;
    MK_UNUSED_LOCAL uint32_t v112, v115, v116, v119, v120, v123, v124, v127, v128, v131, v132, v135, v136, v139, v140;
    MK_UNUSED_LOCAL uint64_t v3, v5, v6, v7, v11, v12, v17, v18, v23, v24, v28, v29, v31, v32, v34, v35;
    MK_UNUSED_LOCAL uint64_t v47, v48, v49, v52, v53, v57, v58, v59, v61, v63, v65, v67, v69, v71, v73, v88;
    MK_UNUSED_LOCAL uint64_t v91, v107, v108, v109, v110, v113, v114, v117, v118, v121, v122, v125, v126, v129, v130, v133;
    MK_UNUSED_LOCAL uint64_t v134, v137, v138;
    MK_UNUSED_LOCAL uint8_t v4, v8, v13, v19, v25, v30, v76;
    for (size_t i = 0; i < 64; ++i) {
        v2.data[i] = UINT64_C(0);
    }
    v3 = UINT64_C(0);
    for (;;) {
        v4 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(16)));
        if (!(v4)) break;
        v5 = mk_i_narrow((uint64_t)(UINT64_C(4)) * (uint64_t)(v3), 64);
        v6 = (v3) % UINT64_C(64);
        v7 = (v5) % UINT64_C(64);
        v8 = (*v1).data[v7];
        v9 = mk_i_narrow((uint64_t)(v8), 32);
        v10 = mk_i_narrow((uint64_t)(v9) << ((uint64_t)(UINT64_C(24)) & 31U), 32);
        v11 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
        v12 = (v11) % UINT64_C(64);
        v13 = (*v1).data[v12];
        v14 = mk_i_narrow((uint64_t)(v13), 32);
        v15 = mk_i_narrow((uint64_t)(v14) << ((uint64_t)(UINT64_C(16)) & 31U), 32);
        v16 = mk_i_narrow((uint64_t)(v10) | (uint64_t)(v15), 32);
        v17 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(2)), 64);
        v18 = (v17) % UINT64_C(64);
        v19 = (*v1).data[v18];
        v20 = mk_i_narrow((uint64_t)(v19), 32);
        v21 = mk_i_narrow((uint64_t)(v20) << ((uint64_t)(UINT64_C(8)) & 31U), 32);
        v22 = mk_i_narrow((uint64_t)(v16) | (uint64_t)(v21), 32);
        v23 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(3)), 64);
        v24 = (v23) % UINT64_C(64);
        v25 = (*v1).data[v24];
        v26 = mk_i_narrow((uint64_t)(v25), 32);
        v27 = mk_i_narrow((uint64_t)(v22) | (uint64_t)(v26), 32);
        v2.data[v6] = v27;
        v28 = v3;
        v29 = mk_i_narrow((uint64_t)(v28) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v29;
    }
    for (;;) {
        v30 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(64)));
        if (!(v30)) break;
        v31 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(15)), 64);
        v32 = (v31) % UINT64_C(64);
        v33 = v2.data[v32];
        v34 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(2)), 64);
        v35 = (v34) % UINT64_C(64);
        v36 = v2.data[v35];
        v37 = mk_fn47(v33, UINT64_C(7));
        v38 = mk_fn47(v33, UINT64_C(18));
        v39 = mk_i_narrow((uint64_t)(v37) ^ (uint64_t)(v38), 32);
        v40 = mk_i_shr(v33, UINT64_C(3), 32, 0);
        v41 = mk_i_narrow((uint64_t)(v39) ^ (uint64_t)(v40), 32);
        v42 = mk_fn47(v36, UINT64_C(17));
        v43 = mk_fn47(v36, UINT64_C(19));
        v44 = mk_i_narrow((uint64_t)(v42) ^ (uint64_t)(v43), 32);
        v45 = mk_i_shr(v36, UINT64_C(10), 32, 0);
        v46 = mk_i_narrow((uint64_t)(v44) ^ (uint64_t)(v45), 32);
        v47 = (v3) % UINT64_C(64);
        v48 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(16)), 64);
        v49 = (v48) % UINT64_C(64);
        v50 = v2.data[v49];
        v51 = (uint32_t)((0U + (uint32_t)(v50)) + (uint32_t)(v41));
        v52 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(7)), 64);
        v53 = (v52) % UINT64_C(64);
        v54 = v2.data[v53];
        v55 = (uint32_t)((0U + (uint32_t)(v51)) + (uint32_t)(v54));
        v56 = (uint32_t)((0U + (uint32_t)(v55)) + (uint32_t)(v46));
        v2.data[v47] = v56;
        v57 = v3;
        v58 = mk_i_narrow((uint64_t)(v57) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v58;
    }
    v59 = (UINT64_C(0)) % UINT64_C(8);
    v60 = (*v0).data[v59];
    v61 = (UINT64_C(1)) % UINT64_C(8);
    v62 = (*v0).data[v61];
    v63 = (UINT64_C(2)) % UINT64_C(8);
    v64 = (*v0).data[v63];
    v65 = (UINT64_C(3)) % UINT64_C(8);
    v66 = (*v0).data[v65];
    v67 = (UINT64_C(4)) % UINT64_C(8);
    v68 = (*v0).data[v67];
    v69 = (UINT64_C(5)) % UINT64_C(8);
    v70 = (*v0).data[v69];
    v71 = (UINT64_C(6)) % UINT64_C(8);
    v72 = (*v0).data[v71];
    v73 = (UINT64_C(7)) % UINT64_C(8);
    v74 = (*v0).data[v73];
    v75 = (mk_a64_uint32_t){ .data = { UINT64_C(1116352408), UINT64_C(1899447441), UINT64_C(3049323471), UINT64_C(3921009573), UINT64_C(961987163), UINT64_C(1508970993), UINT64_C(2453635748), UINT64_C(2870763221), UINT64_C(3624381080), UINT64_C(310598401), UINT64_C(607225278), UINT64_C(1426881987), UINT64_C(1925078388), UINT64_C(2162078206), UINT64_C(2614888103), UINT64_C(3248222580), UINT64_C(3835390401), UINT64_C(4022224774), UINT64_C(264347078), UINT64_C(604807628), UINT64_C(770255983), UINT64_C(1249150122), UINT64_C(1555081692), UINT64_C(1996064986), UINT64_C(2554220882), UINT64_C(2821834349), UINT64_C(2952996808), UINT64_C(3210313671), UINT64_C(3336571891), UINT64_C(3584528711), UINT64_C(113926993), UINT64_C(338241895), UINT64_C(666307205), UINT64_C(773529912), UINT64_C(1294757372), UINT64_C(1396182291), UINT64_C(1695183700), UINT64_C(1986661051), UINT64_C(2177026350), UINT64_C(2456956037), UINT64_C(2730485921), UINT64_C(2820302411), UINT64_C(3259730800), UINT64_C(3345764771), UINT64_C(3516065817), UINT64_C(3600352804), UINT64_C(4094571909), UINT64_C(275423344), UINT64_C(430227734), UINT64_C(506948616), UINT64_C(659060556), UINT64_C(883997877), UINT64_C(958139571), UINT64_C(1322822218), UINT64_C(1537002063), UINT64_C(1747873779), UINT64_C(1955562222), UINT64_C(2024104815), UINT64_C(2227730452), UINT64_C(2361852424), UINT64_C(2428436474), UINT64_C(2756734187), UINT64_C(3204031479), UINT64_C(3329325298) } };
    v3 = UINT64_C(0);
    for (;;) {
        v76 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(64)));
        if (!(v76)) break;
        v77 = mk_fn47(v68, UINT64_C(6));
        v78 = mk_fn47(v68, UINT64_C(11));
        v79 = mk_i_narrow((uint64_t)(v77) ^ (uint64_t)(v78), 32);
        v80 = mk_fn47(v68, UINT64_C(25));
        v81 = mk_i_narrow((uint64_t)(v79) ^ (uint64_t)(v80), 32);
        v82 = mk_i_narrow((uint64_t)(v68) & (uint64_t)(v70), 32);
        v83 = mk_i_narrow(~(uint64_t)(v68), 32);
        v84 = mk_i_narrow((uint64_t)(v83) & (uint64_t)(v72), 32);
        v85 = mk_i_narrow((uint64_t)(v82) ^ (uint64_t)(v84), 32);
        v86 = (uint32_t)((0U + (uint32_t)(v74)) + (uint32_t)(v81));
        v87 = (uint32_t)((0U + (uint32_t)(v86)) + (uint32_t)(v85));
        v88 = (v3) % UINT64_C(64);
        v89 = v75.data[v88];
        v90 = (uint32_t)((0U + (uint32_t)(v87)) + (uint32_t)(v89));
        v91 = (v3) % UINT64_C(64);
        v92 = v2.data[v91];
        v93 = (uint32_t)((0U + (uint32_t)(v90)) + (uint32_t)(v92));
        v94 = mk_fn47(v60, UINT64_C(2));
        v95 = mk_fn47(v60, UINT64_C(13));
        v96 = mk_i_narrow((uint64_t)(v94) ^ (uint64_t)(v95), 32);
        v97 = mk_fn47(v60, UINT64_C(22));
        v98 = mk_i_narrow((uint64_t)(v96) ^ (uint64_t)(v97), 32);
        v99 = mk_i_narrow((uint64_t)(v60) & (uint64_t)(v62), 32);
        v100 = mk_i_narrow((uint64_t)(v60) & (uint64_t)(v64), 32);
        v101 = mk_i_narrow((uint64_t)(v60) & (uint64_t)(mk_i_narrow((uint64_t)(v62) ^ (uint64_t)(v64), 32)), 32);
        v102 = mk_i_narrow((uint64_t)(v62) & (uint64_t)(v64), 32);
        v103 = mk_i_narrow((uint64_t)(v101) ^ (uint64_t)(v102), 32);
        v104 = (uint32_t)((0U + (uint32_t)(v98)) + (uint32_t)(v103));
        v74 = v72;
        v72 = v70;
        v70 = v68;
        v105 = (uint32_t)((0U + (uint32_t)(v66)) + (uint32_t)(v93));
        v68 = v105;
        v66 = v64;
        v64 = v62;
        v62 = v60;
        v106 = (uint32_t)((0U + (uint32_t)(v93)) + (uint32_t)(v104));
        v60 = v106;
        v107 = v3;
        v108 = mk_i_narrow((uint64_t)(v107) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v108;
    }
    v109 = (UINT64_C(0)) % UINT64_C(8);
    v110 = (UINT64_C(0)) % UINT64_C(8);
    v111 = (*v0).data[v110];
    v112 = (uint32_t)((0U + (uint32_t)(v111)) + (uint32_t)(v60));
    (*v0).data[v109] = v112;
    v113 = (UINT64_C(1)) % UINT64_C(8);
    v114 = (UINT64_C(1)) % UINT64_C(8);
    v115 = (*v0).data[v114];
    v116 = (uint32_t)((0U + (uint32_t)(v115)) + (uint32_t)(v62));
    (*v0).data[v113] = v116;
    v117 = (UINT64_C(2)) % UINT64_C(8);
    v118 = (UINT64_C(2)) % UINT64_C(8);
    v119 = (*v0).data[v118];
    v120 = (uint32_t)((0U + (uint32_t)(v119)) + (uint32_t)(v64));
    (*v0).data[v117] = v120;
    v121 = (UINT64_C(3)) % UINT64_C(8);
    v122 = (UINT64_C(3)) % UINT64_C(8);
    v123 = (*v0).data[v122];
    v124 = (uint32_t)((0U + (uint32_t)(v123)) + (uint32_t)(v66));
    (*v0).data[v121] = v124;
    v125 = (UINT64_C(4)) % UINT64_C(8);
    v126 = (UINT64_C(4)) % UINT64_C(8);
    v127 = (*v0).data[v126];
    v128 = (uint32_t)((0U + (uint32_t)(v127)) + (uint32_t)(v68));
    (*v0).data[v125] = v128;
    v129 = (UINT64_C(5)) % UINT64_C(8);
    v130 = (UINT64_C(5)) % UINT64_C(8);
    v131 = (*v0).data[v130];
    v132 = (uint32_t)((0U + (uint32_t)(v131)) + (uint32_t)(v70));
    (*v0).data[v129] = v132;
    v133 = (UINT64_C(6)) % UINT64_C(8);
    v134 = (UINT64_C(6)) % UINT64_C(8);
    v135 = (*v0).data[v134];
    v136 = (uint32_t)((0U + (uint32_t)(v135)) + (uint32_t)(v72));
    (*v0).data[v133] = v136;
    v137 = (UINT64_C(7)) % UINT64_C(8);
    v138 = (UINT64_C(7)) % UINT64_C(8);
    v139 = (*v0).data[v138];
    v140 = (uint32_t)((0U + (uint32_t)(v139)) + (uint32_t)(v74));
    (*v0).data[v137] = v140;
    return (mk_unit){0};
}
static mk_unit mk_fn43(mk_s4 *restrict v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a64_uint8_t v3;
    MK_UNUSED_LOCAL mk_a8_uint32_t v2;
    MK_UNUSED_LOCAL uint64_t v4, v5, v6, v7, v8, v10, v11, v13, v14, v16, v17, v18, v19, v20, v21;
    MK_UNUSED_LOCAL uint8_t v9, v12, v15;
    v2 = (*v0).f0;
    v3 = (*v0).f1;
    v4 = (*v0).f2;
    v5 = mk_i_udivrem(v4, UINT64_C(64), 1);
    v6 = mk_i_narrow((uint64_t)(v5), 64);
    v7 = UINT64_C(0);
    for (;;) {
        v8 = ((*v1)).len;
        v9 = ((uint64_t)(v7) < (uint64_t)(v8));
        if (!(v9)) break;
        v10 = (v6) % UINT64_C(64);
        v11 = v7;
        v12 = (*v1).data[v11];
        v3.data[v10] = v12;
        v13 = v6;
        v14 = mk_i_narrow((uint64_t)(v13) + (uint64_t)(UINT64_C(1)), 64);
        v6 = v14;
        v15 = ((v6) == (UINT64_C(64)));
        if (v15) {
            (void)mk_fn42(&(v2), &(v3));
            v6 = UINT64_C(0);
        }
        v16 = v7;
        v17 = mk_i_narrow((uint64_t)(v16) + (uint64_t)(UINT64_C(1)), 64);
        v7 = v17;
    }
    (*v0).f0 = v2;
    (*v0).f1 = v3;
    v18 = (*v0).f2;
    v19 = ((*v1)).len;
    v20 = mk_i_narrow((uint64_t)(v19), 64);
    v21 = mk_i_narrow((uint64_t)(v18) + (uint64_t)(v20), 64);
    (*v0).f2 = v21;
    return (mk_unit){0};
}
static mk_a32_uint8_t mk_fn44(mk_s4 *v0) {
    (void)&v0;
    MK_UNUSED_LOCAL mk_a32_uint8_t v12;
    MK_UNUSED_LOCAL mk_a64_uint8_t v2, v9;
    MK_UNUSED_LOCAL mk_a8_uint32_t v1;
    MK_UNUSED_LOCAL uint32_t v16, v17, v18, v22, v23;
    MK_UNUSED_LOCAL uint64_t v3, v4, v5, v6, v7, v10, v11, v13, v15, v19, v20, v21, v25, v26;
    MK_UNUSED_LOCAL uint8_t v8, v14, v24;
    v1 = (*v0).f0;
    v2 = (*v0).f1;
    v3 = (*v0).f2;
    v4 = mk_i_udivrem(v3, UINT64_C(64), 1);
    v5 = mk_i_narrow((uint64_t)(v4), 64);
    v6 = (v5) % UINT64_C(64);
    v2.data[v6] = UINT64_C(128);
    v7 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
    (void)mk_fn48(&(v2), v7);
    v8 = ((uint64_t)(v5) >= (uint64_t)(UINT64_C(56)));
    if (v8) {
        (void)mk_fn42(&(v1), &(v2));
        for (size_t i = 0; i < 64; ++i) {
            v9.data[i] = UINT64_C(0);
        }
        v2 = v9;
    }
    v10 = (*v0).f2;
    v11 = mk_i_narrow((uint64_t)(v10) * (uint64_t)(UINT64_C(8)), 64);
    (void)mk_fn49(&(v2), v11);
    (void)mk_fn42(&(v1), &(v2));
    for (size_t i = 0; i < 32; ++i) {
        v12.data[i] = UINT64_C(0);
    }
    v13 = UINT64_C(0);
    for (;;) {
        v14 = ((uint64_t)(v13) < (uint64_t)(UINT64_C(32)));
        if (!(v14)) break;
        v15 = mk_i_udivrem(v13, UINT64_C(4), 1);
        v16 = mk_i_narrow((uint64_t)(v15), 32);
        v17 = mk_i_narrow((uint64_t)(UINT64_C(3)) - (uint64_t)(v16), 32);
        v18 = mk_i_narrow((uint64_t)(v17) * (uint64_t)(UINT64_C(8)), 32);
        v19 = (v13) % UINT64_C(32);
        v20 = mk_i_udivrem(v13, UINT64_C(4), 0);
        v21 = (v20) % UINT64_C(8);
        v22 = v1.data[v21];
        v23 = mk_i_shr(v22, v18, 32, 0);
        v24 = mk_i_narrow((uint64_t)(v23), 8);
        v12.data[v19] = v24;
        v25 = v13;
        v26 = mk_i_narrow((uint64_t)(v25) + (uint64_t)(UINT64_C(1)), 64);
        v13 = v26;
    }
    return v12;
}
static mk_a32_uint8_t mk_fn45(mk_slice_uint8_t *v0) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    mk_s4 v1;
    (void)&v1;
    mk_s4 v2;
    (void)&v2;
    mk_a32_uint8_t v3;
    (void)&v3;
    v1 = mk_fn41();
    v2 = v1;
    (void)mk_fn43(&(v2), &((*v0)));
    v3 = mk_fn44(&(v2));
    return v3;
}
static mk_a28_uint8_t mk_fn46(mk_slice_uint8_t *v0) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    MK_UNUSED_LOCAL mk_a28_uint8_t v6;
    MK_UNUSED_LOCAL mk_a32_uint8_t v4, v5;
    MK_UNUSED_LOCAL mk_a8_uint32_t v3;
    MK_UNUSED_LOCAL mk_s4 v1, v2;
    MK_UNUSED_LOCAL uint64_t v7, v9, v10, v12, v13;
    MK_UNUSED_LOCAL uint8_t v8, v11;
    v1 = mk_fn41();
    v2 = v1;
    v3 = (mk_a8_uint32_t){ .data = { UINT64_C(3238371032), UINT64_C(914150663), UINT64_C(812702999), UINT64_C(4144912697), UINT64_C(4290775857), UINT64_C(1750603025), UINT64_C(1694076839), UINT64_C(3204075428) } };
    v2.f0 = v3;
    (void)mk_fn43(&(v2), &((*v0)));
    v4 = mk_fn44(&(v2));
    v5 = v4;
    for (size_t i = 0; i < 28; ++i) {
        v6.data[i] = UINT64_C(0);
    }
    v7 = UINT64_C(0);
    for (;;) {
        v8 = ((uint64_t)(v7) < (uint64_t)(UINT64_C(28)));
        if (!(v8)) break;
        v9 = (v7) % UINT64_C(28);
        v10 = (v7) % UINT64_C(32);
        v11 = v5.data[v10];
        v6.data[v9] = v11;
        v12 = v7;
        v13 = mk_i_narrow((uint64_t)(v12) + (uint64_t)(UINT64_C(1)), 64);
        v7 = v13;
    }
    return v6;
}
static uint32_t mk_fn47(uint32_t v0, uint32_t v1) {
    (void)&v0;
    (void)&v1;
    uint32_t v2;
    (void)&v2;
    uint32_t v3;
    (void)&v3;
    uint32_t v4;
    (void)&v4;
    uint32_t v5;
    (void)&v5;
    v2 = mk_i_shr(v0, v1, 32, 0);
    v3 = mk_i_narrow((uint64_t)(UINT64_C(32)) - (uint64_t)(v1), 32);
    v4 = mk_i_narrow((uint64_t)(v0) << ((uint64_t)(v3) & 31U), 32);
    v5 = mk_i_narrow((uint64_t)(v2) | (uint64_t)(v4), 32);
    return v5;
}
static mk_unit mk_fn48(mk_a64_uint8_t *restrict v0, uint64_t v1) {
    (void)&v0;
    (void)&v1;
    uint64_t v2;
    (void)&v2;
    uint8_t v3;
    (void)&v3;
    uint64_t v4;
    (void)&v4;
    uint64_t v5;
    (void)&v5;
    uint64_t v6;
    (void)&v6;
    v2 = v1;
    for (;;) {
        v3 = ((uint64_t)(v2) < (uint64_t)(UINT64_C(64)));
        if (!(v3)) break;
        v4 = (v2) % UINT64_C(64);
        (*v0).data[v4] = UINT64_C(0);
        v5 = v2;
        v6 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
        v2 = v6;
    }
    return (mk_unit){0};
}
static mk_unit mk_fn49(mk_a64_uint8_t *restrict v0, uint64_t v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL uint32_t v6, v7;
    MK_UNUSED_LOCAL uint64_t v2, v4, v5, v8, v10, v11;
    MK_UNUSED_LOCAL uint8_t v3, v9;
    v2 = UINT64_C(0);
    for (;;) {
        v3 = ((uint64_t)(v2) < (uint64_t)(UINT64_C(8)));
        if (!(v3)) break;
        v4 = mk_i_narrow((uint64_t)(UINT64_C(63)) - (uint64_t)(v2), 64);
        v5 = (v4) % UINT64_C(64);
        v6 = mk_i_narrow((uint64_t)(v2), 32);
        v7 = mk_i_narrow((uint64_t)(v6) * (uint64_t)(UINT64_C(8)), 32);
        v8 = mk_i_shr(v1, v7, 64, 0);
        v9 = mk_i_narrow((uint64_t)(v8), 8);
        (*v0).data[v5] = v9;
        v10 = v2;
        v11 = mk_i_narrow((uint64_t)(v10) + (uint64_t)(UINT64_C(1)), 64);
        v2 = v11;
    }
    return (mk_unit){0};
}
static mk_unit mk_fn50(void) {
    MK_UNUSED_LOCAL mk_a0_uint8_t v0;
    MK_UNUSED_LOCAL mk_a128_uint8_t v28;
    MK_UNUSED_LOCAL mk_a32_uint8_t v1, v2, v3, v5, v6, v7, v9, v10, v11, v13, v14, v15, v17, v18, v19, v21;
    MK_UNUSED_LOCAL mk_a32_uint8_t v22, v23, v25, v26, v27, v29, v30, v31;
    MK_UNUSED_LOCAL mk_a3_uint8_t v4;
    MK_UNUSED_LOCAL mk_a55_uint8_t v8;
    MK_UNUSED_LOCAL mk_a56_uint8_t v12;
    MK_UNUSED_LOCAL mk_a63_uint8_t v16;
    MK_UNUSED_LOCAL mk_a64_uint8_t v20;
    MK_UNUSED_LOCAL mk_a65_uint8_t v24;
    v0 = (mk_a0_uint8_t){0};
    v1 = mk_fn45(&(mk_slice_uint8_t){ .data = &(uint8_t){0}, .len = UINT64_C(0) });
    v2 = v1;
    v3 = (mk_a32_uint8_t){ .data = { UINT64_C(227), UINT64_C(176), UINT64_C(196), UINT64_C(66), UINT64_C(152), UINT64_C(252), UINT64_C(28), UINT64_C(20), UINT64_C(154), UINT64_C(251), UINT64_C(244), UINT64_C(200), UINT64_C(153), UINT64_C(111), UINT64_C(185), UINT64_C(36), UINT64_C(39), UINT64_C(174), UINT64_C(65), UINT64_C(228), UINT64_C(100), UINT64_C(155), UINT64_C(147), UINT64_C(76), UINT64_C(164), UINT64_C(149), UINT64_C(153), UINT64_C(27), UINT64_C(120), UINT64_C(82), UINT64_C(184), UINT64_C(85) } };
    v4 = (mk_a3_uint8_t){ .data = { UINT64_C(97), UINT64_C(98), UINT64_C(99) } };
    v5 = mk_fn45(&(mk_slice_uint8_t){ .data = v4.data, .len = UINT64_C(3) });
    v6 = v5;
    v7 = (mk_a32_uint8_t){ .data = { UINT64_C(186), UINT64_C(120), UINT64_C(22), UINT64_C(191), UINT64_C(143), UINT64_C(1), UINT64_C(207), UINT64_C(234), UINT64_C(65), UINT64_C(65), UINT64_C(64), UINT64_C(222), UINT64_C(93), UINT64_C(174), UINT64_C(34), UINT64_C(35), UINT64_C(176), UINT64_C(3), UINT64_C(97), UINT64_C(163), UINT64_C(150), UINT64_C(23), UINT64_C(122), UINT64_C(156), UINT64_C(180), UINT64_C(16), UINT64_C(255), UINT64_C(97), UINT64_C(242), UINT64_C(0), UINT64_C(21), UINT64_C(173) } };
    for (size_t i = 0; i < 55; ++i) {
        v8.data[i] = UINT64_C(97);
    }
    v9 = mk_fn45(&(mk_slice_uint8_t){ .data = v8.data, .len = UINT64_C(55) });
    v10 = v9;
    v11 = (mk_a32_uint8_t){ .data = { UINT64_C(159), UINT64_C(67), UINT64_C(144), UINT64_C(248), UINT64_C(211), UINT64_C(12), UINT64_C(45), UINT64_C(217), UINT64_C(46), UINT64_C(201), UINT64_C(240), UINT64_C(149), UINT64_C(182), UINT64_C(94), UINT64_C(43), UINT64_C(154), UINT64_C(233), UINT64_C(176), UINT64_C(169), UINT64_C(37), UINT64_C(165), UINT64_C(37), UINT64_C(142), UINT64_C(36), UINT64_C(28), UINT64_C(159), UINT64_C(30), UINT64_C(145), UINT64_C(15), UINT64_C(115), UINT64_C(67), UINT64_C(24) } };
    for (size_t i = 0; i < 56; ++i) {
        v12.data[i] = UINT64_C(97);
    }
    v13 = mk_fn45(&(mk_slice_uint8_t){ .data = v12.data, .len = UINT64_C(56) });
    v14 = v13;
    v15 = (mk_a32_uint8_t){ .data = { UINT64_C(179), UINT64_C(84), UINT64_C(57), UINT64_C(164), UINT64_C(172), UINT64_C(111), UINT64_C(9), UINT64_C(72), UINT64_C(182), UINT64_C(214), UINT64_C(249), UINT64_C(227), UINT64_C(198), UINT64_C(175), UINT64_C(15), UINT64_C(95), UINT64_C(89), UINT64_C(12), UINT64_C(226), UINT64_C(15), UINT64_C(27), UINT64_C(222), UINT64_C(112), UINT64_C(144), UINT64_C(239), UINT64_C(121), UINT64_C(112), UINT64_C(104), UINT64_C(110), UINT64_C(198), UINT64_C(115), UINT64_C(138) } };
    for (size_t i = 0; i < 63; ++i) {
        v16.data[i] = UINT64_C(97);
    }
    v17 = mk_fn45(&(mk_slice_uint8_t){ .data = v16.data, .len = UINT64_C(63) });
    v18 = v17;
    v19 = (mk_a32_uint8_t){ .data = { UINT64_C(125), UINT64_C(62), UINT64_C(116), UINT64_C(160), UINT64_C(93), UINT64_C(125), UINT64_C(177), UINT64_C(91), UINT64_C(206), UINT64_C(74), UINT64_C(217), UINT64_C(236), UINT64_C(6), UINT64_C(88), UINT64_C(234), UINT64_C(152), UINT64_C(227), UINT64_C(240), UINT64_C(110), UINT64_C(238), UINT64_C(207), UINT64_C(22), UINT64_C(180), UINT64_C(198), UINT64_C(255), UINT64_C(242), UINT64_C(218), UINT64_C(69), UINT64_C(125), UINT64_C(220), UINT64_C(47), UINT64_C(52) } };
    for (size_t i = 0; i < 64; ++i) {
        v20.data[i] = UINT64_C(97);
    }
    v21 = mk_fn45(&(mk_slice_uint8_t){ .data = v20.data, .len = UINT64_C(64) });
    v22 = v21;
    v23 = (mk_a32_uint8_t){ .data = { UINT64_C(255), UINT64_C(224), UINT64_C(84), UINT64_C(254), UINT64_C(122), UINT64_C(224), UINT64_C(203), UINT64_C(109), UINT64_C(198), UINT64_C(92), UINT64_C(58), UINT64_C(249), UINT64_C(182), UINT64_C(29), UINT64_C(82), UINT64_C(9), UINT64_C(244), UINT64_C(57), UINT64_C(133), UINT64_C(29), UINT64_C(180), UINT64_C(61), UINT64_C(11), UINT64_C(165), UINT64_C(153), UINT64_C(115), UINT64_C(55), UINT64_C(223), UINT64_C(21), UINT64_C(70), UINT64_C(104), UINT64_C(235) } };
    for (size_t i = 0; i < 65; ++i) {
        v24.data[i] = UINT64_C(97);
    }
    v25 = mk_fn45(&(mk_slice_uint8_t){ .data = v24.data, .len = UINT64_C(65) });
    v26 = v25;
    v27 = (mk_a32_uint8_t){ .data = { UINT64_C(99), UINT64_C(83), UINT64_C(97), UINT64_C(196), UINT64_C(139), UINT64_C(185), UINT64_C(234), UINT64_C(177), UINT64_C(65), UINT64_C(152), UINT64_C(231), UINT64_C(110), UINT64_C(168), UINT64_C(171), UINT64_C(127), UINT64_C(26), UINT64_C(65), UINT64_C(104), UINT64_C(93), UINT64_C(106), UINT64_C(214), UINT64_C(42), UINT64_C(169), UINT64_C(20), UINT64_C(109), UINT64_C(48), UINT64_C(29), UINT64_C(79), UINT64_C(23), UINT64_C(235), UINT64_C(10), UINT64_C(224) } };
    for (size_t i = 0; i < 128; ++i) {
        v28.data[i] = UINT64_C(97);
    }
    v29 = mk_fn45(&(mk_slice_uint8_t){ .data = v28.data, .len = UINT64_C(128) });
    v30 = v29;
    v31 = (mk_a32_uint8_t){ .data = { UINT64_C(104), UINT64_C(54), UINT64_C(207), UINT64_C(19), UINT64_C(186), UINT64_C(196), UINT64_C(0), UINT64_C(233), UINT64_C(16), UINT64_C(80), UINT64_C(113), UINT64_C(205), UINT64_C(106), UINT64_C(244), UINT64_C(112), UINT64_C(132), UINT64_C(223), UINT64_C(172), UINT64_C(173), UINT64_C(78), UINT64_C(94), UINT64_C(48), UINT64_C(44), UINT64_C(148), UINT64_C(191), UINT64_C(237), UINT64_C(36), UINT64_C(224), UINT64_C(19), UINT64_C(175), UINT64_C(183), UINT64_C(62) } };
    return (mk_unit){0};
}
static mk_unit mk_fn51(void) {
    MK_UNUSED_LOCAL mk_a0_uint8_t v4;
    MK_UNUSED_LOCAL mk_a2_uint8_t v3;
    MK_UNUSED_LOCAL mk_a32_uint8_t v5, v6, v7, v8, v9, v10;
    MK_UNUSED_LOCAL mk_a63_uint8_t v2;
    MK_UNUSED_LOCAL mk_s4 v0, v1;
    v0 = mk_fn41();
    v1 = v0;
    for (size_t i = 0; i < 63; ++i) {
        v2.data[i] = UINT64_C(97);
    }
    v3 = (mk_a2_uint8_t){ .data = { UINT64_C(98), UINT64_C(99) } };
    v4 = (mk_a0_uint8_t){0};
    (void)mk_fn43(&(v1), &(mk_slice_uint8_t){ .data = v2.data, .len = UINT64_C(63) });
    v5 = mk_fn44(&(v1));
    v6 = v5;
    v7 = (mk_a32_uint8_t){ .data = { UINT64_C(125), UINT64_C(62), UINT64_C(116), UINT64_C(160), UINT64_C(93), UINT64_C(125), UINT64_C(177), UINT64_C(91), UINT64_C(206), UINT64_C(74), UINT64_C(217), UINT64_C(236), UINT64_C(6), UINT64_C(88), UINT64_C(234), UINT64_C(152), UINT64_C(227), UINT64_C(240), UINT64_C(110), UINT64_C(238), UINT64_C(207), UINT64_C(22), UINT64_C(180), UINT64_C(198), UINT64_C(255), UINT64_C(242), UINT64_C(218), UINT64_C(69), UINT64_C(125), UINT64_C(220), UINT64_C(47), UINT64_C(52) } };
    (void)mk_fn43(&(v1), &(mk_slice_uint8_t){ .data = &(uint8_t){0}, .len = UINT64_C(0) });
    (void)mk_fn43(&(v1), &(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(2) });
    v8 = mk_fn44(&(v1));
    v9 = v8;
    v10 = (mk_a32_uint8_t){ .data = { UINT64_C(232), UINT64_C(176), UINT64_C(73), UINT64_C(219), UINT64_C(251), UINT64_C(159), UINT64_C(97), UINT64_C(120), UINT64_C(46), UINT64_C(51), UINT64_C(91), UINT64_C(27), UINT64_C(237), UINT64_C(41), UINT64_C(183), UINT64_C(99), UINT64_C(28), UINT64_C(107), UINT64_C(225), UINT64_C(155), UINT64_C(27), UINT64_C(35), UINT64_C(180), UINT64_C(14), UINT64_C(88), UINT64_C(207), UINT64_C(194), UINT64_C(67), UINT64_C(72), UINT64_C(57), UINT64_C(22), UINT64_C(21) } };
    return (mk_unit){0};
}
static mk_unit mk_fn52(void) {
    mk_a3_uint8_t v0;
    (void)&v0;
    mk_a28_uint8_t v1;
    (void)&v1;
    mk_a28_uint8_t v2;
    (void)&v2;
    mk_a28_uint8_t v3;
    (void)&v3;
    v0 = (mk_a3_uint8_t){ .data = { UINT64_C(97), UINT64_C(98), UINT64_C(99) } };
    v1 = mk_fn46(&(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(3) });
    v2 = v1;
    v3 = (mk_a28_uint8_t){ .data = { UINT64_C(35), UINT64_C(9), UINT64_C(125), UINT64_C(34), UINT64_C(52), UINT64_C(5), UINT64_C(216), UINT64_C(34), UINT64_C(134), UINT64_C(66), UINT64_C(164), UINT64_C(119), UINT64_C(189), UINT64_C(162), UINT64_C(85), UINT64_C(179), UINT64_C(42), UINT64_C(173), UINT64_C(188), UINT64_C(228), UINT64_C(189), UINT64_C(160), UINT64_C(179), UINT64_C(247), UINT64_C(227), UINT64_C(108), UINT64_C(157), UINT64_C(167) } };
    return (mk_unit){0};
}
static mk_s6 mk_fn53(mk_e5 v0) {
    (void)&v0;
    mk_a8_uint64_t v1;
    (void)&v1;
    mk_a8_uint64_t v2;
    (void)&v2;
    mk_a128_uint8_t v3;
    (void)&v3;
    mk_s6 v4;
    (void)&v4;
    if ((v0).tag == UINT32_C(0)) {
        v1 = (mk_a8_uint64_t){ .data = { UINT64_C(14680500436340154072), UINT64_C(7105036623409894663), UINT64_C(10473403895298186519), UINT64_C(1526699215303891257), UINT64_C(7436329637833083697), UINT64_C(10282925794625328401), UINT64_C(15784041429090275239), UINT64_C(5167115440072839076) } };
    }
    else if ((v0).tag == UINT32_C(1)) {
        v1 = (mk_a8_uint64_t){ .data = { UINT64_C(7640891576956012808), UINT64_C(13503953896175478587), UINT64_C(4354685564936845355), UINT64_C(11912009170470909681), UINT64_C(5840696475078001361), UINT64_C(11170449401992604703), UINT64_C(2270897969802886507), UINT64_C(6620516959819538809) } };
    }
    else if ((v0).tag == UINT32_C(2)) {
        v1 = (mk_a8_uint64_t){ .data = { UINT64_C(10105294471447203234), UINT64_C(8350123849800275158), UINT64_C(2160240930085379202), UINT64_C(7466358040605728719), UINT64_C(1111592415079452072), UINT64_C(8638871050018654530), UINT64_C(4583966954114332360), UINT64_C(1230299281376055969) } };
    }
    else {
        v1 = (mk_a8_uint64_t){ .data = { UINT64_C(2463787394917988140), UINT64_C(11481187982095705282), UINT64_C(2563595384472711505), UINT64_C(10824532655140301501), UINT64_C(10819967247969091555), UINT64_C(13717434660681038226), UINT64_C(3098927326965381290), UINT64_C(1060366662362279074) } };
    }
    v2 = v1;
    for (size_t i = 0; i < 128; ++i) {
        v3.data[i] = UINT64_C(0);
    }
    v4 = (mk_s6){ v0, v2, v3, UINT64_C(0), UINT64_C(0) };
    return v4;
}
static uint8_t mk_fn54(mk_s6 *restrict v0, mk_slice_uint8_t *v1, uint64_t v2) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_a128_uint8_t v6;
    MK_UNUSED_LOCAL mk_a8_uint64_t v5;
    MK_UNUSED_LOCAL uint64_t v3, v7, v8, v9, v10, v12, v13, v15, v16, v18, v19, v20, v21, v22, v23, v25;
    MK_UNUSED_LOCAL uint64_t v26;
    MK_UNUSED_LOCAL uint8_t v4, v11, v14, v17, v24;
    v3 = ((*v1)).len;
    v4 = ((uint64_t)(v2) > (uint64_t)(v3));
    if (v4) {
        return 0;
    }
    v5 = (*v0).f1;
    v6 = (*v0).f2;
    v7 = (*v0).f3;
    v8 = mk_i_udivrem(v7, UINT64_C(128), 1);
    v9 = mk_i_narrow((uint64_t)(v8), 64);
    v10 = UINT64_C(0);
    if (v2 <= v1->len) {
        for (;;) {
            v11 = ((uint64_t)(v10) < (uint64_t)(v2));
            if (!(v11)) break;
            v12 = (v9) % UINT64_C(128);
            v13 = v10;
            v14 = (*v1).data[v13];
            v6.data[v12] = v14;
            v15 = v9;
            v16 = mk_i_narrow((uint64_t)(v15) + (uint64_t)(UINT64_C(1)), 64);
            v9 = v16;
            v17 = ((v9) == (UINT64_C(128)));
            if (v17) {
                (void)mk_fn60(&(v5), &(v6));
                v9 = UINT64_C(0);
            }
            v18 = v10;
            v19 = mk_i_narrow((uint64_t)(v18) + (uint64_t)(UINT64_C(1)), 64);
            v10 = v19;
        }
    }
    else {
        for (;;) {
            v11 = ((uint64_t)(v10) < (uint64_t)(v2));
            if (!(v11)) break;
            v12 = (v9) % UINT64_C(128);
            v13 = ((v10) < ((*v1)).len ? (v10) : (v10) % (((*v1)).len + (((*v1)).len == 0)));
            v14 = (*v1).data[v13];
            v6.data[v12] = v14;
            v15 = v9;
            v16 = mk_i_narrow((uint64_t)(v15) + (uint64_t)(UINT64_C(1)), 64);
            v9 = v16;
            v17 = ((v9) == (UINT64_C(128)));
            if (v17) {
                (void)mk_fn60(&(v5), &(v6));
                v9 = UINT64_C(0);
            }
            v18 = v10;
            v19 = mk_i_narrow((uint64_t)(v18) + (uint64_t)(UINT64_C(1)), 64);
            v10 = v19;
        }
    }
    (*v0).f1 = v5;
    (*v0).f2 = v6;
    v20 = (*v0).f3;
    v21 = mk_i_narrow((uint64_t)(v2), 64);
    v22 = mk_i_narrow((uint64_t)(v20) + (uint64_t)(v21), 64);
    v23 = (*v0).f3;
    v24 = ((uint64_t)(v22) < (uint64_t)(v23));
    if (v24) {
        v25 = (*v0).f4;
        v26 = mk_i_narrow((uint64_t)(v25) + (uint64_t)(UINT64_C(1)), 64);
        (*v0).f4 = v26;
    }
    (*v0).f3 = v22;
    return 1;
}
static mk_unit mk_fn55(mk_s6 *restrict v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    uint64_t v2;
    (void)&v2;
    uint8_t v3;
    (void)&v3;
    uint8_t v4;
    (void)&v4;
    v2 = ((*v1)).len;
    v3 = mk_fn54(&((*v0)), &((*v1)), v2);
    v4 = v3;
    return (mk_unit){0};
}
static uint8_t mk_fn56(mk_s6 *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a128_uint8_t v8, v15;
    MK_UNUSED_LOCAL mk_a8_uint64_t v7;
    MK_UNUSED_LOCAL mk_e5 v3;
    MK_UNUSED_LOCAL uint32_t v30, v31, v32;
    MK_UNUSED_LOCAL uint64_t v2, v4, v5, v9, v10, v11, v12, v13, v16, v17, v18, v19, v20, v21, v22, v23;
    MK_UNUSED_LOCAL uint64_t v25, v26, v27, v28, v29, v33, v35, v36;
    MK_UNUSED_LOCAL uint8_t v6, v14, v24, v34;
    v3 = (*v0).f0;
    if ((v3).tag == UINT32_C(0)) {
        v2 = UINT64_C(48);
    }
    else if ((v3).tag == UINT32_C(1)) {
        v2 = UINT64_C(64);
    }
    else if ((v3).tag == UINT32_C(2)) {
        v2 = UINT64_C(28);
    }
    else {
        v2 = UINT64_C(32);
    }
    v4 = v2;
    v5 = ((*v1)).len;
    v6 = !(((v5) == (v4)));
    if (v6) {
        return 0;
    }
    v7 = (*v0).f1;
    v8 = (*v0).f2;
    v9 = (*v0).f3;
    v10 = mk_i_udivrem(v9, UINT64_C(128), 1);
    v11 = mk_i_narrow((uint64_t)(v10), 64);
    v12 = (v11) % UINT64_C(128);
    v8.data[v12] = UINT64_C(128);
    v13 = mk_i_narrow((uint64_t)(v11) + (uint64_t)(UINT64_C(1)), 64);
    (void)mk_fn61(&(v8), v13);
    v14 = ((uint64_t)(v11) >= (uint64_t)(UINT64_C(112)));
    if (v14) {
        (void)mk_fn60(&(v7), &(v8));
        for (size_t i = 0; i < 128; ++i) {
            v15.data[i] = UINT64_C(0);
        }
        v8 = v15;
    }
    v16 = (*v0).f4;
    v17 = mk_i_narrow((uint64_t)(v16) << ((uint64_t)(UINT64_C(3)) & 63U), 64);
    v18 = (*v0).f3;
    v19 = mk_i_shr(v18, UINT64_C(61), 64, 0);
    v20 = mk_i_narrow((uint64_t)(v17) | (uint64_t)(v19), 64);
    v21 = (*v0).f3;
    v22 = mk_i_narrow((uint64_t)(v21) << ((uint64_t)(UINT64_C(3)) & 63U), 64);
    (void)mk_fn62(&(v8), v20, v22);
    (void)mk_fn60(&(v7), &(v8));
    v23 = UINT64_C(0);
    if (v4 <= v1->len) {
        for (;;) {
            v24 = ((uint64_t)(v23) < (uint64_t)(v4));
            if (!(v24)) break;
            v25 = v23;
            v26 = mk_i_udivrem(v23, UINT64_C(8), 0);
            v27 = (v26) % UINT64_C(8);
            v28 = v7.data[v27];
            v29 = mk_i_udivrem(v23, UINT64_C(8), 1);
            v30 = mk_i_narrow((uint64_t)(v29), 32);
            v31 = mk_i_narrow((uint64_t)(UINT64_C(7)) - (uint64_t)(v30), 32);
            v32 = mk_i_narrow((uint64_t)(v31) * (uint64_t)(UINT64_C(8)), 32);
            v33 = mk_i_shr(v28, v32, 64, 0);
            v34 = mk_i_narrow((uint64_t)(v33), 8);
            (*v1).data[v25] = v34;
            v35 = v23;
            v36 = mk_i_narrow((uint64_t)(v35) + (uint64_t)(UINT64_C(1)), 64);
            v23 = v36;
        }
    }
    else {
        for (;;) {
            v24 = ((uint64_t)(v23) < (uint64_t)(v4));
            if (!(v24)) break;
            v25 = ((v23) < ((*v1)).len ? (v23) : (v23) % (((*v1)).len + (((*v1)).len == 0)));
            v26 = mk_i_udivrem(v23, UINT64_C(8), 0);
            v27 = (v26) % UINT64_C(8);
            v28 = v7.data[v27];
            v29 = mk_i_udivrem(v23, UINT64_C(8), 1);
            v30 = mk_i_narrow((uint64_t)(v29), 32);
            v31 = mk_i_narrow((uint64_t)(UINT64_C(7)) - (uint64_t)(v30), 32);
            v32 = mk_i_narrow((uint64_t)(v31) * (uint64_t)(UINT64_C(8)), 32);
            v33 = mk_i_shr(v28, v32, 64, 0);
            v34 = mk_i_narrow((uint64_t)(v33), 8);
            (*v1).data[v25] = v34;
            v35 = v23;
            v36 = mk_i_narrow((uint64_t)(v35) + (uint64_t)(UINT64_C(1)), 64);
            v23 = v36;
        }
    }
    return 1;
}
static mk_a64_uint8_t mk_fn57(mk_s6 *v0) {
    (void)&v0;
    MK_UNUSED_LOCAL mk_a128_uint8_t v2, v9;
    MK_UNUSED_LOCAL mk_a64_uint8_t v17;
    MK_UNUSED_LOCAL mk_a8_uint64_t v1;
    MK_UNUSED_LOCAL uint32_t v25, v26, v27;
    MK_UNUSED_LOCAL uint64_t v3, v4, v5, v6, v7, v10, v11, v12, v13, v14, v15, v16, v18, v20, v21, v22;
    MK_UNUSED_LOCAL uint64_t v23, v24, v28, v30, v31;
    MK_UNUSED_LOCAL uint8_t v8, v19, v29;
    v1 = (*v0).f1;
    v2 = (*v0).f2;
    v3 = (*v0).f3;
    v4 = mk_i_udivrem(v3, UINT64_C(128), 1);
    v5 = mk_i_narrow((uint64_t)(v4), 64);
    v6 = (v5) % UINT64_C(128);
    v2.data[v6] = UINT64_C(128);
    v7 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
    (void)mk_fn61(&(v2), v7);
    v8 = ((uint64_t)(v5) >= (uint64_t)(UINT64_C(112)));
    if (v8) {
        (void)mk_fn60(&(v1), &(v2));
        for (size_t i = 0; i < 128; ++i) {
            v9.data[i] = UINT64_C(0);
        }
        v2 = v9;
    }
    v10 = (*v0).f4;
    v11 = mk_i_narrow((uint64_t)(v10) << ((uint64_t)(UINT64_C(3)) & 63U), 64);
    v12 = (*v0).f3;
    v13 = mk_i_shr(v12, UINT64_C(61), 64, 0);
    v14 = mk_i_narrow((uint64_t)(v11) | (uint64_t)(v13), 64);
    v15 = (*v0).f3;
    v16 = mk_i_narrow((uint64_t)(v15) << ((uint64_t)(UINT64_C(3)) & 63U), 64);
    (void)mk_fn62(&(v2), v14, v16);
    (void)mk_fn60(&(v1), &(v2));
    for (size_t i = 0; i < 64; ++i) {
        v17.data[i] = UINT64_C(0);
    }
    v18 = UINT64_C(0);
    for (;;) {
        v19 = ((uint64_t)(v18) < (uint64_t)(UINT64_C(64)));
        if (!(v19)) break;
        v20 = (v18) % UINT64_C(64);
        v21 = mk_i_udivrem(v18, UINT64_C(8), 0);
        v22 = (v21) % UINT64_C(8);
        v23 = v1.data[v22];
        v24 = mk_i_udivrem(v18, UINT64_C(8), 1);
        v25 = mk_i_narrow((uint64_t)(v24), 32);
        v26 = mk_i_narrow((uint64_t)(UINT64_C(7)) - (uint64_t)(v25), 32);
        v27 = mk_i_narrow((uint64_t)(v26) * (uint64_t)(UINT64_C(8)), 32);
        v28 = mk_i_shr(v23, v27, 64, 0);
        v29 = mk_i_narrow((uint64_t)(v28), 8);
        v17.data[v20] = v29;
        v30 = v18;
        v31 = mk_i_narrow((uint64_t)(v30) + (uint64_t)(UINT64_C(1)), 64);
        v18 = v31;
    }
    return v17;
}
static uint8_t mk_fn58(mk_e5 v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    mk_slice_uint8_t view2 = *v2;
    v2 = &view2;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    mk_s6 v3;
    (void)&v3;
    mk_s6 v4;
    (void)&v4;
    uint8_t v5;
    (void)&v5;
    v3 = mk_fn53(v0);
    v4 = v3;
    (void)mk_fn55(&(v4), &((*v1)));
    v5 = mk_fn56(&(v4), &((*v2)));
    return v5;
}
static uint64_t mk_fn59(uint64_t v0, uint32_t v1) {
    (void)&v0;
    (void)&v1;
    uint64_t v2;
    (void)&v2;
    uint32_t v3;
    (void)&v3;
    uint64_t v4;
    (void)&v4;
    uint64_t v5;
    (void)&v5;
    v2 = mk_i_shr(v0, v1, 64, 0);
    v3 = mk_i_narrow((uint64_t)(UINT64_C(64)) - (uint64_t)(v1), 32);
    v4 = mk_i_narrow((uint64_t)(v0) << ((uint64_t)(v3) & 63U), 64);
    v5 = mk_i_narrow((uint64_t)(v2) | (uint64_t)(v4), 64);
    return v5;
}
static mk_unit mk_fn60(mk_a8_uint64_t *restrict v0, mk_a128_uint8_t *v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a80_uint64_t v2, v62;
    MK_UNUSED_LOCAL uint64_t v3, v5, v6, v7, v8, v9, v10, v11, v13, v14, v15, v16, v18, v19, v20, v21;
    MK_UNUSED_LOCAL uint64_t v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37;
    MK_UNUSED_LOCAL uint64_t v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53;
    MK_UNUSED_LOCAL uint64_t v54, v55, v56, v57, v58, v59, v60, v61, v64, v65, v66, v67, v68, v69, v70, v71;
    MK_UNUSED_LOCAL uint64_t v72, v73, v74, v75, v76, v77, v78, v79, v80, v81, v82, v83, v84, v85, v86, v87;
    MK_UNUSED_LOCAL uint64_t v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103;
    MK_UNUSED_LOCAL uint64_t v104, v105, v106, v107, v108, v109, v110, v111, v112, v113, v114, v115, v116, v117, v118, v119;
    MK_UNUSED_LOCAL uint64_t v120, v121, v122, v123, v124, v125, v126, v127;
    MK_UNUSED_LOCAL uint8_t v4, v12, v17, v63;
    for (size_t i = 0; i < 80; ++i) {
        v2.data[i] = UINT64_C(0);
    }
    v3 = UINT64_C(0);
    for (;;) {
        v4 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(128)));
        if (!(v4)) break;
        v5 = mk_i_udivrem(v3, UINT64_C(8), 0);
        v6 = (v5) % UINT64_C(80);
        v7 = mk_i_udivrem(v3, UINT64_C(8), 0);
        v8 = (v7) % UINT64_C(80);
        v9 = v2.data[v8];
        v10 = mk_i_narrow((uint64_t)(v9) << ((uint64_t)(UINT64_C(8)) & 63U), 64);
        v11 = (v3) % UINT64_C(128);
        v12 = (*v1).data[v11];
        v13 = mk_i_narrow((uint64_t)(v12), 64);
        v14 = mk_i_narrow((uint64_t)(v10) | (uint64_t)(v13), 64);
        v2.data[v6] = v14;
        v15 = v3;
        v16 = mk_i_narrow((uint64_t)(v15) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v16;
    }
    v3 = UINT64_C(16);
    for (;;) {
        v17 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(80)));
        if (!(v17)) break;
        v18 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(15)), 64);
        v19 = (v18) % UINT64_C(80);
        v20 = v2.data[v19];
        v21 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(2)), 64);
        v22 = (v21) % UINT64_C(80);
        v23 = v2.data[v22];
        v24 = mk_fn59(v20, UINT64_C(1));
        v25 = mk_fn59(v20, UINT64_C(8));
        v26 = mk_i_narrow((uint64_t)(v24) ^ (uint64_t)(v25), 64);
        v27 = mk_i_shr(v20, UINT64_C(7), 64, 0);
        v28 = mk_i_narrow((uint64_t)(v26) ^ (uint64_t)(v27), 64);
        v29 = mk_fn59(v23, UINT64_C(19));
        v30 = mk_fn59(v23, UINT64_C(61));
        v31 = mk_i_narrow((uint64_t)(v29) ^ (uint64_t)(v30), 64);
        v32 = mk_i_shr(v23, UINT64_C(6), 64, 0);
        v33 = mk_i_narrow((uint64_t)(v31) ^ (uint64_t)(v32), 64);
        v34 = (v3) % UINT64_C(80);
        v35 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(16)), 64);
        v36 = (v35) % UINT64_C(80);
        v37 = v2.data[v36];
        v38 = mk_i_narrow((uint64_t)(v37) + (uint64_t)(v28), 64);
        v39 = mk_i_narrow((uint64_t)(v3) - (uint64_t)(UINT64_C(7)), 64);
        v40 = (v39) % UINT64_C(80);
        v41 = v2.data[v40];
        v42 = mk_i_narrow((uint64_t)(v38) + (uint64_t)(v41), 64);
        v43 = mk_i_narrow((uint64_t)(v42) + (uint64_t)(v33), 64);
        v2.data[v34] = v43;
        v44 = v3;
        v45 = mk_i_narrow((uint64_t)(v44) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v45;
    }
    v46 = (UINT64_C(0)) % UINT64_C(8);
    v47 = (*v0).data[v46];
    v48 = (UINT64_C(1)) % UINT64_C(8);
    v49 = (*v0).data[v48];
    v50 = (UINT64_C(2)) % UINT64_C(8);
    v51 = (*v0).data[v50];
    v52 = (UINT64_C(3)) % UINT64_C(8);
    v53 = (*v0).data[v52];
    v54 = (UINT64_C(4)) % UINT64_C(8);
    v55 = (*v0).data[v54];
    v56 = (UINT64_C(5)) % UINT64_C(8);
    v57 = (*v0).data[v56];
    v58 = (UINT64_C(6)) % UINT64_C(8);
    v59 = (*v0).data[v58];
    v60 = (UINT64_C(7)) % UINT64_C(8);
    v61 = (*v0).data[v60];
    v62 = (mk_a80_uint64_t){ .data = { UINT64_C(4794697086780616226), UINT64_C(8158064640168781261), UINT64_C(13096744586834688815), UINT64_C(16840607885511220156), UINT64_C(4131703408338449720), UINT64_C(6480981068601479193), UINT64_C(10538285296894168987), UINT64_C(12329834152419229976), UINT64_C(15566598209576043074), UINT64_C(1334009975649890238), UINT64_C(2608012711638119052), UINT64_C(6128411473006802146), UINT64_C(8268148722764581231), UINT64_C(9286055187155687089), UINT64_C(11230858885718282805), UINT64_C(13951009754708518548), UINT64_C(16472876342353939154), UINT64_C(17275323862435702243), UINT64_C(1135362057144423861), UINT64_C(2597628984639134821), UINT64_C(3308224258029322869), UINT64_C(5365058923640841347), UINT64_C(6679025012923562964), UINT64_C(8573033837759648693), UINT64_C(10970295158949994411), UINT64_C(12119686244451234320), UINT64_C(12683024718118986047), UINT64_C(13788192230050041572), UINT64_C(14330467153632333762), UINT64_C(15395433587784984357), UINT64_C(489312712824947311), UINT64_C(1452737877330783856), UINT64_C(2861767655752347644), UINT64_C(3322285676063803686), UINT64_C(5560940570517711597), UINT64_C(5996557281743188959), UINT64_C(7280758554555802590), UINT64_C(8532644243296465576), UINT64_C(9350256976987008742), UINT64_C(10552545826968843579), UINT64_C(11727347734174303076), UINT64_C(12113106623233404929), UINT64_C(14000437183269869457), UINT64_C(14369950271660146224), UINT64_C(15101387698204529176), UINT64_C(15463397548674623760), UINT64_C(17586052441742319658), UINT64_C(1182934255886127544), UINT64_C(1847814050463011016), UINT64_C(2177327727835720531), UINT64_C(2830643537854262169), UINT64_C(3796741975233480872), UINT64_C(4115178125766777443), UINT64_C(5681478168544905931), UINT64_C(6601373596472566643), UINT64_C(7507060721942968483), UINT64_C(8399075790359081724), UINT64_C(8693463985226723168), UINT64_C(9568029438360202098), UINT64_C(10144078919501101548), UINT64_C(10430055236837252648), UINT64_C(11840083180663258601), UINT64_C(13761210420658862357), UINT64_C(14299343276471374635), UINT64_C(14566680578165727644), UINT64_C(15097957966210449927), UINT64_C(16922976911328602910), UINT64_C(17689382322260857208), UINT64_C(500013540394364858), UINT64_C(748580250866718886), UINT64_C(1242879168328830382), UINT64_C(1977374033974150939), UINT64_C(2944078676154940804), UINT64_C(3659926193048069267), UINT64_C(4368137639120453308), UINT64_C(4836135668995329356), UINT64_C(5532061633213252278), UINT64_C(6448918945643986474), UINT64_C(6902733635092675308), UINT64_C(7801388544844847127) } };
    v3 = UINT64_C(0);
    for (;;) {
        v63 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(80)));
        if (!(v63)) break;
        v64 = mk_fn59(v55, UINT64_C(14));
        v65 = mk_fn59(v55, UINT64_C(18));
        v66 = mk_i_narrow((uint64_t)(v64) ^ (uint64_t)(v65), 64);
        v67 = mk_fn59(v55, UINT64_C(41));
        v68 = mk_i_narrow((uint64_t)(v66) ^ (uint64_t)(v67), 64);
        v69 = mk_i_narrow((uint64_t)(v55) & (uint64_t)(v57), 64);
        v70 = mk_i_narrow(~(uint64_t)(v55), 64);
        v71 = mk_i_narrow((uint64_t)(v70) & (uint64_t)(v59), 64);
        v72 = mk_i_narrow((uint64_t)(v69) ^ (uint64_t)(v71), 64);
        v73 = mk_i_narrow((uint64_t)(v61) + (uint64_t)(v68), 64);
        v74 = mk_i_narrow((uint64_t)(v73) + (uint64_t)(v72), 64);
        v75 = (v3) % UINT64_C(80);
        v76 = v62.data[v75];
        v77 = mk_i_narrow((uint64_t)(v74) + (uint64_t)(v76), 64);
        v78 = (v3) % UINT64_C(80);
        v79 = v2.data[v78];
        v80 = mk_i_narrow((uint64_t)(v77) + (uint64_t)(v79), 64);
        v81 = mk_fn59(v47, UINT64_C(28));
        v82 = mk_fn59(v47, UINT64_C(34));
        v83 = mk_i_narrow((uint64_t)(v81) ^ (uint64_t)(v82), 64);
        v84 = mk_fn59(v47, UINT64_C(39));
        v85 = mk_i_narrow((uint64_t)(v83) ^ (uint64_t)(v84), 64);
        v86 = mk_i_narrow((uint64_t)(v47) & (uint64_t)(v49), 64);
        v87 = mk_i_narrow((uint64_t)(v47) & (uint64_t)(v51), 64);
        v88 = mk_i_narrow((uint64_t)(v47) & (uint64_t)(mk_i_narrow((uint64_t)(v49) ^ (uint64_t)(v51), 64)), 64);
        v89 = mk_i_narrow((uint64_t)(v49) & (uint64_t)(v51), 64);
        v90 = mk_i_narrow((uint64_t)(v88) ^ (uint64_t)(v89), 64);
        v91 = mk_i_narrow((uint64_t)(v85) + (uint64_t)(v90), 64);
        v61 = v59;
        v59 = v57;
        v57 = v55;
        v92 = mk_i_narrow((uint64_t)(v53) + (uint64_t)(v80), 64);
        v55 = v92;
        v53 = v51;
        v51 = v49;
        v49 = v47;
        v93 = mk_i_narrow((uint64_t)(v80) + (uint64_t)(v91), 64);
        v47 = v93;
        v94 = v3;
        v95 = mk_i_narrow((uint64_t)(v94) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v95;
    }
    v96 = (UINT64_C(0)) % UINT64_C(8);
    v97 = (UINT64_C(0)) % UINT64_C(8);
    v98 = (*v0).data[v97];
    v99 = mk_i_narrow((uint64_t)(v98) + (uint64_t)(v47), 64);
    (*v0).data[v96] = v99;
    v100 = (UINT64_C(1)) % UINT64_C(8);
    v101 = (UINT64_C(1)) % UINT64_C(8);
    v102 = (*v0).data[v101];
    v103 = mk_i_narrow((uint64_t)(v102) + (uint64_t)(v49), 64);
    (*v0).data[v100] = v103;
    v104 = (UINT64_C(2)) % UINT64_C(8);
    v105 = (UINT64_C(2)) % UINT64_C(8);
    v106 = (*v0).data[v105];
    v107 = mk_i_narrow((uint64_t)(v106) + (uint64_t)(v51), 64);
    (*v0).data[v104] = v107;
    v108 = (UINT64_C(3)) % UINT64_C(8);
    v109 = (UINT64_C(3)) % UINT64_C(8);
    v110 = (*v0).data[v109];
    v111 = mk_i_narrow((uint64_t)(v110) + (uint64_t)(v53), 64);
    (*v0).data[v108] = v111;
    v112 = (UINT64_C(4)) % UINT64_C(8);
    v113 = (UINT64_C(4)) % UINT64_C(8);
    v114 = (*v0).data[v113];
    v115 = mk_i_narrow((uint64_t)(v114) + (uint64_t)(v55), 64);
    (*v0).data[v112] = v115;
    v116 = (UINT64_C(5)) % UINT64_C(8);
    v117 = (UINT64_C(5)) % UINT64_C(8);
    v118 = (*v0).data[v117];
    v119 = mk_i_narrow((uint64_t)(v118) + (uint64_t)(v57), 64);
    (*v0).data[v116] = v119;
    v120 = (UINT64_C(6)) % UINT64_C(8);
    v121 = (UINT64_C(6)) % UINT64_C(8);
    v122 = (*v0).data[v121];
    v123 = mk_i_narrow((uint64_t)(v122) + (uint64_t)(v59), 64);
    (*v0).data[v120] = v123;
    v124 = (UINT64_C(7)) % UINT64_C(8);
    v125 = (UINT64_C(7)) % UINT64_C(8);
    v126 = (*v0).data[v125];
    v127 = mk_i_narrow((uint64_t)(v126) + (uint64_t)(v61), 64);
    (*v0).data[v124] = v127;
    return (mk_unit){0};
}
static mk_unit mk_fn61(mk_a128_uint8_t *restrict v0, uint64_t v1) {
    (void)&v0;
    (void)&v1;
    uint64_t v2;
    (void)&v2;
    uint8_t v3;
    (void)&v3;
    uint64_t v4;
    (void)&v4;
    uint64_t v5;
    (void)&v5;
    uint64_t v6;
    (void)&v6;
    v2 = v1;
    for (;;) {
        v3 = ((uint64_t)(v2) < (uint64_t)(UINT64_C(128)));
        if (!(v3)) break;
        v4 = (v2) % UINT64_C(128);
        (*v0).data[v4] = UINT64_C(0);
        v5 = v2;
        v6 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
        v2 = v6;
    }
    return (mk_unit){0};
}
static mk_unit mk_fn62(mk_a128_uint8_t *restrict v0, uint64_t v1, uint64_t v2) {
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL uint32_t v7, v8, v13, v14;
    MK_UNUSED_LOCAL uint64_t v3, v5, v6, v9, v11, v12, v15, v17, v18;
    MK_UNUSED_LOCAL uint8_t v4, v10, v16;
    v3 = UINT64_C(0);
    for (;;) {
        v4 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(8)));
        if (!(v4)) break;
        v5 = mk_i_narrow((uint64_t)(UINT64_C(119)) - (uint64_t)(v3), 64);
        v6 = (v5) % UINT64_C(128);
        v7 = mk_i_narrow((uint64_t)(v3), 32);
        v8 = mk_i_narrow((uint64_t)(v7) * (uint64_t)(UINT64_C(8)), 32);
        v9 = mk_i_shr(v1, v8, 64, 0);
        v10 = mk_i_narrow((uint64_t)(v9), 8);
        (*v0).data[v6] = v10;
        v11 = mk_i_narrow((uint64_t)(UINT64_C(127)) - (uint64_t)(v3), 64);
        v12 = (v11) % UINT64_C(128);
        v13 = mk_i_narrow((uint64_t)(v3), 32);
        v14 = mk_i_narrow((uint64_t)(v13) * (uint64_t)(UINT64_C(8)), 32);
        v15 = mk_i_shr(v2, v14, 64, 0);
        v16 = mk_i_narrow((uint64_t)(v15), 8);
        (*v0).data[v12] = v16;
        v17 = v3;
        v18 = mk_i_narrow((uint64_t)(v17) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v18;
    }
    return (mk_unit){0};
}
static mk_unit mk_fn63(void) {
    MK_UNUSED_LOCAL mk_a111_uint8_t v0;
    MK_UNUSED_LOCAL mk_a112_uint8_t v6;
    MK_UNUSED_LOCAL mk_a128_uint8_t v12;
    MK_UNUSED_LOCAL mk_a129_uint8_t v18;
    MK_UNUSED_LOCAL mk_a28_uint8_t v13, v17;
    MK_UNUSED_LOCAL mk_a32_uint8_t v19, v23;
    MK_UNUSED_LOCAL mk_a48_uint8_t v1, v5;
    MK_UNUSED_LOCAL mk_a64_uint8_t v7, v11;
    MK_UNUSED_LOCAL mk_e5 v2, v8, v14, v20;
    MK_UNUSED_LOCAL uint8_t v3, v4, v9, v10, v15, v16, v21, v22;
    for (size_t i = 0; i < 111; ++i) {
        v0.data[i] = UINT64_C(97);
    }
    for (size_t i = 0; i < 48; ++i) {
        v1.data[i] = UINT64_C(0);
    }
    v2 = (mk_e5){ .tag = UINT32_C(0) };
    v3 = mk_fn58(v2, &(mk_slice_uint8_t){ .data = v0.data, .len = UINT64_C(111) }, &(mk_slice_uint8_t){ .data = v1.data, .len = UINT64_C(48) });
    v4 = v3;
    v5 = (mk_a48_uint8_t){ .data = { UINT64_C(60), UINT64_C(55), UINT64_C(149), UINT64_C(80), UINT64_C(81), UINT64_C(203), UINT64_C(92), UINT64_C(48), UINT64_C(38), UINT64_C(249), UINT64_C(77), UINT64_C(85), UINT64_C(29), UINT64_C(91), UINT64_C(94), UINT64_C(42), UINT64_C(195), UINT64_C(141), UINT64_C(87), UINT64_C(42), UINT64_C(228), UINT64_C(224), UINT64_C(113), UINT64_C(114), UINT64_C(8), UINT64_C(95), UINT64_C(237), UINT64_C(129), UINT64_C(248), UINT64_C(70), UINT64_C(107), UINT64_C(143), UINT64_C(144), UINT64_C(220), UINT64_C(35), UINT64_C(168), UINT64_C(255), UINT64_C(205), UINT64_C(234), UINT64_C(11), UINT64_C(141), UINT64_C(142), UINT64_C(88), UINT64_C(232), UINT64_C(253), UINT64_C(172), UINT64_C(200), UINT64_C(10) } };
    for (size_t i = 0; i < 112; ++i) {
        v6.data[i] = UINT64_C(97);
    }
    for (size_t i = 0; i < 64; ++i) {
        v7.data[i] = UINT64_C(0);
    }
    v8 = (mk_e5){ .tag = UINT32_C(1) };
    v9 = mk_fn58(v8, &(mk_slice_uint8_t){ .data = v6.data, .len = UINT64_C(112) }, &(mk_slice_uint8_t){ .data = v7.data, .len = UINT64_C(64) });
    v10 = v9;
    v11 = (mk_a64_uint8_t){ .data = { UINT64_C(192), UINT64_C(29), UINT64_C(8), UINT64_C(14), UINT64_C(253), UINT64_C(73), UINT64_C(39), UINT64_C(118), UINT64_C(161), UINT64_C(196), UINT64_C(59), UINT64_C(210), UINT64_C(61), UINT64_C(217), UINT64_C(157), UINT64_C(10), UINT64_C(46), UINT64_C(98), UINT64_C(109), UINT64_C(72), UINT64_C(30), UINT64_C(22), UINT64_C(120), UINT64_C(46), UINT64_C(117), UINT64_C(213), UINT64_C(76), UINT64_C(37), UINT64_C(3), UINT64_C(181), UINT64_C(220), UINT64_C(50), UINT64_C(189), UINT64_C(5), UINT64_C(240), UINT64_C(241), UINT64_C(186), UINT64_C(51), UINT64_C(229), UINT64_C(104), UINT64_C(184), UINT64_C(143), UINT64_C(210), UINT64_C(217), UINT64_C(112), UINT64_C(146), UINT64_C(155), UINT64_C(113), UINT64_C(158), UINT64_C(203), UINT64_C(177), UINT64_C(82), UINT64_C(245), UINT64_C(143), UINT64_C(19), UINT64_C(10), UINT64_C(64), UINT64_C(124), UINT64_C(136), UINT64_C(48), UINT64_C(96), UINT64_C(75), UINT64_C(112), UINT64_C(202) } };
    for (size_t i = 0; i < 128; ++i) {
        v12.data[i] = UINT64_C(97);
    }
    for (size_t i = 0; i < 28; ++i) {
        v13.data[i] = UINT64_C(0);
    }
    v14 = (mk_e5){ .tag = UINT32_C(2) };
    v15 = mk_fn58(v14, &(mk_slice_uint8_t){ .data = v12.data, .len = UINT64_C(128) }, &(mk_slice_uint8_t){ .data = v13.data, .len = UINT64_C(28) });
    v16 = v15;
    v17 = (mk_a28_uint8_t){ .data = { UINT64_C(38), UINT64_C(27), UINT64_C(148), UINT64_C(188), UINT64_C(186), UINT64_C(85), UINT64_C(66), UINT64_C(100), UINT64_C(179), UINT64_C(183), UINT64_C(56), UINT64_C(233), UINT64_C(224), UINT64_C(158), UINT64_C(125), UINT64_C(198), UINT64_C(138), UINT64_C(200), UINT64_C(224), UINT64_C(180), UINT64_C(200), UINT64_C(81), UINT64_C(127), UINT64_C(233), UINT64_C(187), UINT64_C(124), UINT64_C(54), UINT64_C(23) } };
    for (size_t i = 0; i < 129; ++i) {
        v18.data[i] = UINT64_C(97);
    }
    for (size_t i = 0; i < 32; ++i) {
        v19.data[i] = UINT64_C(0);
    }
    v20 = (mk_e5){ .tag = UINT32_C(3) };
    v21 = mk_fn58(v20, &(mk_slice_uint8_t){ .data = v18.data, .len = UINT64_C(129) }, &(mk_slice_uint8_t){ .data = v19.data, .len = UINT64_C(32) });
    v22 = v21;
    v23 = (mk_a32_uint8_t){ .data = { UINT64_C(251), UINT64_C(144), UINT64_C(53), UINT64_C(201), UINT64_C(0), UINT64_C(158), UINT64_C(212), UINT64_C(166), UINT64_C(14), UINT64_C(55), UINT64_C(81), UINT64_C(3), UINT64_C(57), UINT64_C(235), UINT64_C(219), UINT64_C(28), UINT64_C(119), UINT64_C(19), UINT64_C(57), UINT64_C(243), UINT64_C(10), UINT64_C(165), UINT64_C(129), UINT64_C(213), UINT64_C(222), UINT64_C(163), UINT64_C(105), UINT64_C(10), UINT64_C(82), UINT64_C(76), UINT64_C(35), UINT64_C(241) } };
    return (mk_unit){0};
}
static mk_unit mk_fn64(void) {
    MK_UNUSED_LOCAL mk_a127_uint8_t v3;
    MK_UNUSED_LOCAL mk_a1_uint8_t v4;
    MK_UNUSED_LOCAL mk_a63_uint8_t v5, v6;
    MK_UNUSED_LOCAL mk_a64_uint8_t v9, v12;
    MK_UNUSED_LOCAL mk_e5 v0;
    MK_UNUSED_LOCAL mk_s6 v1, v2;
    MK_UNUSED_LOCAL uint8_t v7, v8, v10, v11;
    v0 = (mk_e5){ .tag = UINT32_C(1) };
    v1 = mk_fn53(v0);
    v2 = v1;
    for (size_t i = 0; i < 127; ++i) {
        v3.data[i] = UINT64_C(97);
    }
    v4 = (mk_a1_uint8_t){ .data = { UINT64_C(97) } };
    (void)mk_fn55(&(v2), &(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(127) });
    for (size_t i = 0; i < 63; ++i) {
        v5.data[i] = UINT64_C(165);
    }
    v6 = v5;
    v7 = mk_fn56(&(v2), &(mk_slice_uint8_t){ .data = v5.data, .len = UINT64_C(63) });
    v8 = v7;
    (void)mk_fn55(&(v2), &(mk_slice_uint8_t){ .data = v4.data, .len = UINT64_C(1) });
    for (size_t i = 0; i < 64; ++i) {
        v9.data[i] = UINT64_C(0);
    }
    v10 = mk_fn56(&(v2), &(mk_slice_uint8_t){ .data = v9.data, .len = UINT64_C(64) });
    v11 = v10;
    v12 = (mk_a64_uint8_t){ .data = { UINT64_C(183), UINT64_C(61), UINT64_C(25), UINT64_C(41), UINT64_C(170), UINT64_C(97), UINT64_C(89), UINT64_C(52), UINT64_C(230), UINT64_C(26), UINT64_C(135), UINT64_C(21), UINT64_C(150), UINT64_C(179), UINT64_C(243), UINT64_C(179), UINT64_C(51), UINT64_C(89), UINT64_C(244), UINT64_C(43), UINT64_C(129), UINT64_C(117), UINT64_C(96), UINT64_C(46), UINT64_C(137), UINT64_C(247), UINT64_C(224), UINT64_C(110), UINT64_C(95), UINT64_C(101), UINT64_C(138), UINT64_C(36), UINT64_C(54), UINT64_C(103), UINT64_C(128), UINT64_C(126), UINT64_C(211), UINT64_C(0), UINT64_C(49), UINT64_C(75), UINT64_C(149), UINT64_C(202), UINT64_C(205), UINT64_C(213), UINT64_C(121), UINT64_C(243), UINT64_C(227), UINT64_C(58), UINT64_C(189), UINT64_C(251), UINT64_C(227), UINT64_C(81), UINT64_C(144), UINT64_C(149), UINT64_C(25), UINT64_C(168), UINT64_C(70), UINT64_C(212), UINT64_C(101), UINT64_C(197), UINT64_C(149), UINT64_C(130), UINT64_C(243), UINT64_C(33) } };
    return (mk_unit){0};
}
static mk_unit mk_fn65(void) {
    MK_UNUSED_LOCAL mk_a3_uint8_t v14;
    MK_UNUSED_LOCAL mk_a4_uint8_t v3;
    MK_UNUSED_LOCAL mk_e5 v0, v4, v11;
    MK_UNUSED_LOCAL mk_s6 v1, v2, v5, v6, v12, v13;
    MK_UNUSED_LOCAL uint8_t v7, v8, v9, v10;
    v0 = (mk_e5){ .tag = UINT32_C(1) };
    v1 = mk_fn53(v0);
    v2 = v1;
    v3 = (mk_a4_uint8_t){ .data = { UINT64_C(97), UINT64_C(98), UINT64_C(99), UINT64_C(33) } };
    v4 = (mk_e5){ .tag = UINT32_C(1) };
    v5 = mk_fn53(v4);
    v6 = v5;
    v7 = mk_fn54(&(v2), &(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(4) }, UINT64_C(5));
    v8 = v7;
    v9 = mk_fn54(&(v2), &(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(4) }, UINT64_C(3));
    v10 = v9;
    v11 = (mk_e5){ .tag = UINT32_C(1) };
    v12 = mk_fn53(v11);
    v13 = v12;
    v14 = (mk_a3_uint8_t){ .data = { UINT64_C(97), UINT64_C(98), UINT64_C(99) } };
    (void)mk_fn55(&(v13), &(mk_slice_uint8_t){ .data = v14.data, .len = UINT64_C(3) });
    return (mk_unit){0};
}
static uint8_t mk_fn66(mk_slice_uint8_t *v0) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    mk_a4_uint64_t v1;
    (void)&v1;
    mk_a4_uint64_t v2;
    (void)&v2;
    mk_a4_uint64_t v3;
    (void)&v3;
    mk_s7 v4;
    (void)&v4;
    uint8_t v5;
    (void)&v5;
    uint8_t v6;
    (void)&v6;
    v1 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v2 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v3 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v4 = (mk_s7){ v1, v2, v3 };
    v5 = mk_fn117(&((*v0)), &(v4));
    v6 = v5;
    return v6;
}
static uint8_t mk_fn67(mk_slice_uint8_t *v0, mk_a65_uint8_t *restrict v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a4_uint64_t v2, v3, v4, v21, v22, v23, v24;
    MK_UNUSED_LOCAL mk_a65_uint8_t v11, v25;
    MK_UNUSED_LOCAL mk_s7 v5;
    MK_UNUSED_LOCAL uint64_t v9, v12, v13, v14, v16, v17, v18, v19;
    MK_UNUSED_LOCAL uint8_t v6, v7, v8, v10, v15, v20;
    v2 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v3 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v4 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v5 = (mk_s7){ v2, v3, v4 };
    v6 = mk_fn117(&((*v0)), &(v5));
    v7 = v6;
    v8 = !(v7);
    if (v8) {
        return 0;
    }
    v9 = ((*v0)).len;
    v10 = ((v9) == (UINT64_C(65)));
    if (v10) {
        for (size_t i = 0; i < 65; ++i) {
            v11.data[i] = UINT64_C(0);
        }
        v12 = UINT64_C(0);
        v13 = UINT64_C(65);
        v14 = v12;
        for (;;) {
            v15 = ((uint64_t)(v14) < (uint64_t)(v13));
            if (!(v15)) break;
            v16 = v14;
            v17 = mk_i_narrow((uint64_t)(v14) + (uint64_t)(UINT64_C(1)), 64);
            v14 = v17;
            v18 = (v16) % UINT64_C(65);
            v19 = ((v16) < ((*v0)).len ? (v16) : (v16) % (((*v0)).len + (((*v0)).len == 0)));
            v20 = (*v0).data[v19];
            v11.data[v18] = v20;
        }
        (*v1) = v11;
        return 1;
    }
    v21 = v5.f0;
    v22 = mk_fn98(v21);
    v23 = v5.f1;
    v24 = mk_fn98(v23);
    v25 = mk_fn118(v22, v24);
    (*v1) = v25;
    return 1;
}
static uint8_t mk_fn68(mk_slice_uint8_t *v0, mk_a33_uint8_t *restrict v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a33_uint8_t v13;
    MK_UNUSED_LOCAL mk_a4_uint64_t v2, v3, v4, v9, v10, v11, v12;
    MK_UNUSED_LOCAL mk_s7 v5;
    MK_UNUSED_LOCAL uint8_t v6, v7, v8;
    v2 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v3 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v4 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v5 = (mk_s7){ v2, v3, v4 };
    v6 = mk_fn117(&((*v0)), &(v5));
    v7 = v6;
    v8 = !(v7);
    if (v8) {
        return 0;
    }
    v9 = v5.f0;
    v10 = mk_fn98(v9);
    v11 = v5.f1;
    v12 = mk_fn98(v11);
    v13 = mk_fn119(v10, v12);
    (*v1) = v13;
    return 1;
}
static uint8_t mk_fn69(mk_a32_uint8_t *v0, mk_a32_uint8_t *v1, mk_a65_uint8_t *restrict v2) {
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_a4_uint64_t v25, v26, v27;
    MK_UNUSED_LOCAL mk_a65_uint8_t v3;
    MK_UNUSED_LOCAL mk_s7 v28;
    MK_UNUSED_LOCAL uint64_t v4, v5, v6, v8, v9, v10, v11, v12, v14, v15, v16, v18, v19, v20, v21, v22;
    MK_UNUSED_LOCAL uint64_t v24;
    MK_UNUSED_LOCAL uint8_t v7, v13, v17, v23, v29, v30, v31;
    for (size_t i = 0; i < 65; ++i) {
        v3.data[i] = UINT64_C(0);
    }
    v4 = UINT64_C(0);
    v5 = UINT64_C(32);
    v6 = v4;
    for (;;) {
        v7 = ((uint64_t)(v6) < (uint64_t)(v5));
        if (!(v7)) break;
        v8 = v6;
        v9 = mk_i_narrow((uint64_t)(v6) + (uint64_t)(UINT64_C(1)), 64);
        v6 = v9;
        v10 = mk_i_narrow((uint64_t)(UINT64_C(1)) + (uint64_t)(v8), 64);
        v11 = (v10) % UINT64_C(65);
        v12 = (v8) % UINT64_C(32);
        v13 = (*v0).data[v12];
        v3.data[v11] = v13;
    }
    v14 = UINT64_C(0);
    v15 = UINT64_C(32);
    v16 = v14;
    for (;;) {
        v17 = ((uint64_t)(v16) < (uint64_t)(v15));
        if (!(v17)) break;
        v18 = v16;
        v19 = mk_i_narrow((uint64_t)(v16) + (uint64_t)(UINT64_C(1)), 64);
        v16 = v19;
        v20 = mk_i_narrow((uint64_t)(UINT64_C(33)) + (uint64_t)(v18), 64);
        v21 = (v20) % UINT64_C(65);
        v22 = (v18) % UINT64_C(32);
        v23 = (*v1).data[v22];
        v3.data[v21] = v23;
    }
    v24 = (UINT64_C(0)) % UINT64_C(65);
    v3.data[v24] = UINT64_C(4);
    v25 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v26 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v27 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v28 = (mk_s7){ v25, v26, v27 };
    v29 = mk_fn117(&(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(65) }, &(v28));
    v30 = v29;
    v31 = !(v30);
    if (v31) {
        return 0;
    }
    (*v2) = v3;
    return 1;
}
static uint8_t mk_fn70(mk_a32_uint8_t *v0) {
    (void)&v0;
    mk_a4_uint64_t v1;
    (void)&v1;
    uint8_t v2;
    (void)&v2;
    uint8_t v3;
    (void)&v3;
    v1 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v2 = mk_fn120(&((*v0)), &(v1));
    v3 = v2;
    return v3;
}
static uint8_t mk_fn71(mk_a32_uint8_t *v0, mk_a65_uint8_t *restrict v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a16_mk_s7 v70;
    MK_UNUSED_LOCAL mk_a4_uint64_t v2, v6, v7, v8, v10, v11, v12, v14, v15, v16, v18, v19, v20, v22, v23, v24;
    MK_UNUSED_LOCAL mk_a4_uint64_t v26, v27, v28, v30, v31, v32, v34, v35, v36, v38, v39, v40, v42, v43, v44, v46;
    MK_UNUSED_LOCAL mk_a4_uint64_t v47, v48, v50, v51, v52, v54, v55, v56, v58, v59, v60, v62, v63, v64, v66, v67;
    MK_UNUSED_LOCAL mk_a4_uint64_t v68, v73, v74;
    MK_UNUSED_LOCAL mk_a65_uint8_t v75;
    MK_UNUSED_LOCAL mk_s7 v9, v13, v17, v21, v25, v29, v33, v37, v41, v45, v49, v53, v57, v61, v65, v69;
    MK_UNUSED_LOCAL mk_s7 v71;
    MK_UNUSED_LOCAL mk_s9 v72;
    MK_UNUSED_LOCAL uint8_t v3, v4, v5;
    v2 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v3 = mk_fn120(&((*v0)), &(v2));
    v4 = v3;
    v5 = !(v4);
    if (v5) {
        return 0;
    }
    v6 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v7 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v8 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v9 = (mk_s7){ v6, v7, v8 };
    v10 = (mk_a4_uint64_t){ .data = { UINT64_C(8784043285714375740), UINT64_C(8483257759279461889), UINT64_C(8789745728267363600), UINT64_C(1770019616739251654) } };
    v11 = (mk_a4_uint64_t){ .data = { UINT64_C(15992936863339206154), UINT64_C(10037038012062884956), UINT64_C(15197544864945402661), UINT64_C(9615747158586711429) } };
    v12 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v13 = (mk_s7){ v10, v11, v12 };
    v14 = (mk_a4_uint64_t){ .data = { UINT64_C(9583737883674400333), UINT64_C(12279877754802111101), UINT64_C(8296198976379850969), UINT64_C(17778859909846088251) } };
    v15 = (mk_a4_uint64_t){ .data = { UINT64_C(3401986641240187301), UINT64_C(1525831644595056632), UINT64_C(1849003687033449918), UINT64_C(8702493044913179195) } };
    v16 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v17 = (mk_s7){ v14, v15, v16 };
    v18 = (mk_a4_uint64_t){ .data = { UINT64_C(18423170064697770279), UINT64_C(12693387071620743675), UINT64_C(7398701556189346968), UINT64_C(2779682216903406718) } };
    v19 = (mk_a4_uint64_t){ .data = { UINT64_C(12703629940499916779), UINT64_C(6358598532389273114), UINT64_C(8683512038509439374), UINT64_C(15415938252666293255) } };
    v20 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v21 = (mk_s7){ v18, v19, v20 };
    v22 = (mk_a4_uint64_t){ .data = { UINT64_C(8408419572923862476), UINT64_C(5066733120953500019), UINT64_C(926242532005776114), UINT64_C(6301489109130024811) } };
    v23 = (mk_a4_uint64_t){ .data = { UINT64_C(3285079390283344806), UINT64_C(1685054835664548935), UINT64_C(7740622190510199342), UINT64_C(9561507292862134371) } };
    v24 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v25 = (mk_s7){ v22, v23, v24 };
    v26 = (mk_a4_uint64_t){ .data = { UINT64_C(13698695174800826869), UINT64_C(10442832251048252285), UINT64_C(10672604962207744524), UINT64_C(14485711676978308040) } };
    v27 = (mk_a4_uint64_t){ .data = { UINT64_C(16947216143812808464), UINT64_C(8342189264337602603), UINT64_C(3837253281927274344), UINT64_C(8331789856935110934) } };
    v28 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v29 = (mk_s7){ v26, v27, v28 };
    v30 = (mk_a4_uint64_t){ .data = { UINT64_C(4627808394696681034), UINT64_C(6174000022702321214), UINT64_C(15351247319787348909), UINT64_C(1371147458593240691) } };
    v31 = (mk_a4_uint64_t){ .data = { UINT64_C(10651965436787680331), UINT64_C(2998319090323362997), UINT64_C(17592419471314886417), UINT64_C(11874181791118522207) } };
    v32 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v33 = (mk_s7){ v30, v31, v32 };
    v34 = (mk_a4_uint64_t){ .data = { UINT64_C(524165018444839759), UINT64_C(3157588572894920951), UINT64_C(17599692088379947784), UINT64_C(1421537803477597699) } };
    v35 = (mk_a4_uint64_t){ .data = { UINT64_C(2902517390503550285), UINT64_C(7440776657136679901), UINT64_C(17263207614729765269), UINT64_C(16928425260420958311) } };
    v36 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v37 = (mk_s7){ v34, v35, v36 };
    v38 = (mk_a4_uint64_t){ .data = { UINT64_C(2878166099891431311), UINT64_C(5056053391262430293), UINT64_C(10345032411278802027), UINT64_C(13214556496570163981) } };
    v39 = (mk_a4_uint64_t){ .data = { UINT64_C(17698482058276194679), UINT64_C(2441850938900527637), UINT64_C(1314061001345252336), UINT64_C(6263402014353842038) } };
    v40 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v41 = (mk_s7){ v38, v39, v40 };
    v42 = (mk_a4_uint64_t){ .data = { UINT64_C(8487436533858443496), UINT64_C(12386798851261442113), UINT64_C(3224748875345095424), UINT64_C(16166568617729909099) } };
    v43 = (mk_a4_uint64_t){ .data = { UINT64_C(2213369110503306004), UINT64_C(6246347469485852131), UINT64_C(3129440554298978074), UINT64_C(605269941184323483) } };
    v44 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v45 = (mk_s7){ v42, v43, v44 };
    v46 = (mk_a4_uint64_t){ .data = { UINT64_C(3177531230451277512), UINT64_C(11022989490494865721), UINT64_C(8321856985295555401), UINT64_C(14727273563873821327) } };
    v47 = (mk_a4_uint64_t){ .data = { UINT64_C(876865438755954294), UINT64_C(14139765236890058248), UINT64_C(6880705719513638354), UINT64_C(8678887646434118325) } };
    v48 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v49 = (mk_s7){ v46, v47, v48 };
    v50 = (mk_a4_uint64_t){ .data = { UINT64_C(16896703203004244996), UINT64_C(11377226897030111200), UINT64_C(2302364246994590389), UINT64_C(4499255394192625779) } };
    v51 = (mk_a4_uint64_t){ .data = { UINT64_C(1906858144627445384), UINT64_C(2670515414718439880), UINT64_C(868537809054295101), UINT64_C(7535366755622172814) } };
    v52 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v53 = (mk_s7){ v50, v51, v52 };
    v54 = (mk_a4_uint64_t){ .data = { UINT64_C(339769604981749608), UINT64_C(12384581172556225075), UINT64_C(2596838235904096350), UINT64_C(5684069910326796630) } };
    v55 = (mk_a4_uint64_t){ .data = { UINT64_C(913125548148611907), UINT64_C(1661497269948077623), UINT64_C(2892028918424825190), UINT64_C(9220412792897768138) } };
    v56 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v57 = (mk_s7){ v54, v55, v56 };
    v58 = (mk_a4_uint64_t){ .data = { UINT64_C(14754959387565938441), UINT64_C(1023838193204581133), UINT64_C(13599978343236540433), UINT64_C(8323909593307920217) } };
    v59 = (mk_a4_uint64_t){ .data = { UINT64_C(3852032956982813055), UINT64_C(7526785533690696419), UINT64_C(8993798556223495105), UINT64_C(18140648187477079959) } };
    v60 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v61 = (mk_s7){ v58, v59, v60 };
    v62 = (mk_a4_uint64_t){ .data = { UINT64_C(11692087196810962506), UINT64_C(1328079167955601379), UINT64_C(1664008958165329504), UINT64_C(18063501818261063470) } };
    v63 = (mk_a4_uint64_t){ .data = { UINT64_C(2861243404839114859), UINT64_C(13702578580056324034), UINT64_C(16781565866279299035), UINT64_C(1524194541633674171) } };
    v64 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v65 = (mk_s7){ v62, v63, v64 };
    v66 = (mk_a4_uint64_t){ .data = { UINT64_C(8267721299596412251), UINT64_C(273633183929630283), UINT64_C(17164190306640434032), UINT64_C(16332882679719778825) } };
    v67 = (mk_a4_uint64_t){ .data = { UINT64_C(4663567915067622493), UINT64_C(15521151801790569253), UINT64_C(7273215397645141911), UINT64_C(2324445691280731636) } };
    v68 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v69 = (mk_s7){ v66, v67, v68 };
    v70 = (mk_a16_mk_s7){ .data = { v9, v13, v17, v21, v25, v29, v33, v37, v41, v45, v49, v53, v57, v61, v65, v69 } };
    v71 = mk_fn114(v2, &(v70));
    v72 = mk_fn116(v71);
    v73 = v72.f0;
    v74 = v72.f1;
    v75 = mk_fn118(v73, v74);
    (*v1) = v75;
    return 1;
}
static uint8_t mk_fn72(mk_slice_uint8_t *v0, mk_a32_uint8_t *v1, mk_a32_uint8_t *v2, mk_a32_uint8_t *v3) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    (void)&v3;
    uint8_t v4;
    (void)&v4;
    v4 = mk_fn121(&((*v0)), &((*v1)), &((*v2)), &((*v3)), 0);
    return v4;
}
static uint8_t mk_fn73(mk_slice_uint8_t *v0, mk_a32_uint8_t *v1, mk_a32_uint8_t *v2, mk_a32_uint8_t *v3) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    (void)&v3;
    uint8_t v4;
    (void)&v4;
    v4 = mk_fn121(&((*v0)), &((*v1)), &((*v2)), &((*v3)), 1);
    return v4;
}
static uint8_t mk_fn74(mk_slice_uint8_t *v0, mk_a32_uint8_t *v1, mk_slice_uint8_t *v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view2 = *v2;
    v2 = &view2;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    uint64_t v3;
    (void)&v3;
    uint8_t v4;
    (void)&v4;
    mk_a32_uint8_t v5;
    (void)&v5;
    mk_a32_uint8_t v6;
    (void)&v6;
    mk_a32_uint8_t v7;
    (void)&v7;
    mk_a32_uint8_t v8;
    (void)&v8;
    uint8_t v9;
    (void)&v9;
    v3 = ((*v2)).len;
    v4 = !(((v3) == (UINT64_C(64))));
    if (v4) {
        return 0;
    }
    v5 = mk_fn122(&((*v2)), UINT64_C(0));
    v6 = v5;
    v7 = mk_fn122(&((*v2)), UINT64_C(32));
    v8 = v7;
    v9 = mk_fn121(&((*v0)), &((*v1)), &(v6), &(v8), 0);
    return v9;
}
static uint8_t mk_fn75(mk_slice_uint8_t *v0, mk_a32_uint8_t *v1, mk_slice_uint8_t *v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view2 = *v2;
    v2 = &view2;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_a32_uint8_t v7, v8, v9, v10;
    MK_UNUSED_LOCAL mk_a64_uint8_t v3;
    MK_UNUSED_LOCAL uint8_t v4, v5, v6, v11;
    for (size_t i = 0; i < 64; ++i) {
        v3.data[i] = UINT64_C(0);
    }
    v4 = mk_fn76(&((*v2)), &(v3));
    v5 = v4;
    v6 = !(v5);
    if (v6) {
        return 0;
    }
    v7 = mk_fn122(&(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(64) }, UINT64_C(0));
    v8 = v7;
    v9 = mk_fn122(&(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(64) }, UINT64_C(32));
    v10 = v9;
    v11 = mk_fn121(&((*v0)), &((*v1)), &(v8), &(v10), 0);
    return v11;
}
static uint8_t mk_fn76(mk_slice_uint8_t *v0, mk_a64_uint8_t *restrict v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a64_uint8_t v14;
    MK_UNUSED_LOCAL uint64_t v2, v6, v9, v11, v12, v15, v16, v18, v19;
    MK_UNUSED_LOCAL uint8_t v3, v4, v5, v7, v8, v10, v13, v17, v20;
    v2 = ((*v0)).len;
    v3 = ((uint64_t)(v2) < (uint64_t)(UINT64_C(8)));
    if (v3) {
        v4 = 1;
    }
    else {
        v5 = ((uint64_t)(v2) > (uint64_t)(UINT64_C(72)));
        v4 = v5;
    }
    if (v4) {
        return 0;
    }
    v6 = ((UINT64_C(0)) < ((*v0)).len ? (UINT64_C(0)) : (UINT64_C(0)) % (((*v0)).len + (((*v0)).len == 0)));
    v7 = (*v0).data[v6];
    v8 = !(((v7) == (UINT64_C(48))));
    if (v8) {
        return 0;
    }
    v9 = ((UINT64_C(1)) < ((*v0)).len ? (UINT64_C(1)) : (UINT64_C(1)) % (((*v0)).len + (((*v0)).len == 0)));
    v10 = (*v0).data[v9];
    v11 = mk_i_narrow((uint64_t)(v10), 64);
    v12 = mk_i_narrow((uint64_t)(v11) + (uint64_t)(UINT64_C(2)), 64);
    v13 = !(((v12) == (v2)));
    if (v13) {
        return 0;
    }
    for (size_t i = 0; i < 64; ++i) {
        v14.data[i] = UINT64_C(0);
    }
    v15 = mk_fn123(&((*v0)), UINT64_C(2), &(v14), UINT64_C(0));
    v16 = v15;
    v17 = ((v16) == (UINT64_C(0)));
    if (v17) {
        return 0;
    }
    v18 = mk_fn123(&((*v0)), v16, &(v14), UINT64_C(32));
    v19 = v18;
    v20 = !(((v19) == (v2)));
    if (v20) {
        return 0;
    }
    (*v1) = v14;
    return 1;
}
static uint64_t mk_fn77(mk_a64_uint8_t *v0, mk_a72_uint8_t *restrict v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a72_uint8_t v2;
    MK_UNUSED_LOCAL uint64_t v3, v4, v5, v6, v7, v8, v9;
    MK_UNUSED_LOCAL uint8_t v10;
    for (size_t i = 0; i < 72; ++i) {
        v2.data[i] = UINT64_C(0);
    }
    v3 = (UINT64_C(0)) % UINT64_C(72);
    v2.data[v3] = UINT64_C(48);
    v4 = mk_fn124(&((*v0)), UINT64_C(0), &(v2), UINT64_C(2));
    v5 = v4;
    v6 = mk_fn124(&((*v0)), UINT64_C(32), &(v2), v5);
    v7 = v6;
    v8 = (UINT64_C(1)) % UINT64_C(72);
    v9 = mk_i_narrow((uint64_t)(v7) - (uint64_t)(UINT64_C(2)), 64);
    v10 = mk_i_narrow((uint64_t)(v9), 8);
    v2.data[v8] = v10;
    (*v1) = v2;
    return v7;
}
static uint8_t mk_fn78(mk_a32_uint8_t *v0, mk_a32_uint8_t *v1, mk_a32_uint8_t *v2, mk_a64_uint8_t *restrict v3) {
    (void)&v0;
    (void)&v1;
    (void)&v2;
    (void)&v3;
    uint8_t v4;
    (void)&v4;
    uint8_t v5;
    (void)&v5;
    v4 = mk_fn125(&((*v0)), &((*v1)), &((*v2)), &((*v3)));
    v5 = v4;
    return v5;
}
static uint8_t mk_fn79(mk_a32_uint8_t *v0, mk_a32_uint8_t *v1, mk_a32_uint8_t *restrict v2) {
    (void)&v0;
    (void)&v1;
    (void)&v2;
    uint8_t v3;
    (void)&v3;
    uint8_t v4;
    (void)&v4;
    v3 = mk_fn127(&((*v0)), &((*v1)), &((*v2)));
    v4 = v3;
    return v4;
}
static uint8_t mk_fn80(mk_a32_uint8_t *v0, mk_a32_uint8_t *v1, mk_a64_uint8_t *restrict v2) {
    (void)&v0;
    (void)&v1;
    (void)&v2;
    uint8_t v3;
    (void)&v3;
    uint8_t v4;
    (void)&v4;
    v3 = mk_fn128(&((*v0)), &((*v1)), &((*v2)));
    v4 = v3;
    return v4;
}
static uint8_t mk_fn81(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_a32_uint8_t *v2, mk_a32_uint8_t *v3) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    (void)&v3;
    mk_a32_uint8_t v4;
    (void)&v4;
    mk_a32_uint8_t v5;
    (void)&v5;
    uint8_t v6;
    (void)&v6;
    v4 = mk_fn45(&((*v1)));
    v5 = v4;
    v6 = mk_fn121(&((*v0)), &(v5), &((*v2)), &((*v3)), 0);
    return v6;
}
static uint8_t mk_fn82(mk_a32_uint8_t *v0, mk_slice_uint8_t *v1, mk_a64_uint8_t *restrict v2) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    mk_a32_uint8_t v3;
    (void)&v3;
    mk_a32_uint8_t v4;
    (void)&v4;
    uint8_t v5;
    (void)&v5;
    uint8_t v6;
    (void)&v6;
    v3 = mk_fn45(&((*v1)));
    v4 = v3;
    v5 = mk_fn128(&((*v0)), &(v4), &((*v2)));
    v6 = v5;
    return v6;
}
static mk_s8 mk_fn83(uint64_t v0, uint64_t v1, uint64_t v2) {
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_s8 v11;
    MK_UNUSED_LOCAL mk_u128 v3, v4, v5, v6, v7, v9;
    MK_UNUSED_LOCAL uint64_t v8, v10;
    v3 = ((mk_u128)(uint64_t)(v0));
    v4 = ((mk_u128)(uint64_t)(v1));
    v5 = (((mk_u128)(v3)) + ((mk_u128)(v4)));
    v6 = ((mk_u128)(uint64_t)(v2));
    v7 = (((mk_u128)(v5)) + ((mk_u128)(v6)));
    v8 = mk_i_narrow((uint64_t)((mk_u128)(v7)), 64);
    v9 = mk_w_shr(((mk_u128)(v7)), (uint64_t)(UINT64_C(64)), 0);
    v10 = mk_i_narrow((uint64_t)((mk_u128)(v9)), 64);
    v11 = (mk_s8){ v8, v10 };
    return v11;
}
static mk_s8 mk_fn84(uint64_t v0, uint64_t v1, uint64_t v2) {
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_s8 v12;
    MK_UNUSED_LOCAL mk_u128 v3, v4, v5, v6, v7, v9;
    MK_UNUSED_LOCAL uint64_t v8, v10, v11;
    v3 = ((mk_u128)(uint64_t)(v0));
    v4 = ((mk_u128)(uint64_t)(v1));
    v5 = (((mk_u128)(v3)) - ((mk_u128)(v4)));
    v6 = ((mk_u128)(uint64_t)(v2));
    v7 = (((mk_u128)(v5)) - ((mk_u128)(v6)));
    v8 = mk_i_narrow((uint64_t)((mk_u128)(v7)), 64);
    v9 = mk_w_shr(((mk_u128)(v7)), (uint64_t)(UINT64_C(64)), 0);
    v10 = mk_i_narrow((uint64_t)((mk_u128)(v9)), 64);
    v11 = mk_i_shr(v10, UINT64_C(63), 64, 0);
    v12 = (mk_s8){ v8, v11 };
    return v12;
}
static mk_s8 mk_fn85(uint64_t v0, uint64_t v1, uint64_t v2, uint64_t v3) {
    (void)&v0;
    (void)&v1;
    (void)&v2;
    (void)&v3;
    MK_UNUSED_LOCAL mk_s8 v14;
    MK_UNUSED_LOCAL mk_u128 v4, v5, v6, v7, v8, v9, v10, v12;
    MK_UNUSED_LOCAL uint64_t v11, v13;
    v4 = ((mk_u128)(uint64_t)(v1));
    v5 = ((mk_u128)(uint64_t)(v2));
    v6 = (((mk_u128)(v4)) * ((mk_u128)(v5)));
    v7 = ((mk_u128)(uint64_t)(v0));
    v8 = (((mk_u128)(v6)) + ((mk_u128)(v7)));
    v9 = ((mk_u128)(uint64_t)(v3));
    v10 = (((mk_u128)(v8)) + ((mk_u128)(v9)));
    v11 = mk_i_narrow((uint64_t)((mk_u128)(v10)), 64);
    v12 = mk_w_shr(((mk_u128)(v10)), (uint64_t)(UINT64_C(64)), 0);
    v13 = mk_i_narrow((uint64_t)((mk_u128)(v12)), 64);
    v14 = (mk_s8){ v11, v13 };
    return v14;
}
static mk_a4_uint64_t mk_fn86(mk_a4_uint64_t v0, mk_a4_uint64_t v1, uint64_t v2) {
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_a4_uint64_t v3;
    MK_UNUSED_LOCAL uint64_t v4, v5, v6, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18;
    MK_UNUSED_LOCAL uint8_t v7;
    v3 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v4 = UINT64_C(0);
    v5 = UINT64_C(4);
    v6 = v4;
    for (;;) {
        v7 = ((uint64_t)(v6) < (uint64_t)(v5));
        if (!(v7)) break;
        v8 = v6;
        v9 = mk_i_narrow((uint64_t)(v6) + (uint64_t)(UINT64_C(1)), 64);
        v6 = v9;
        v10 = (v8) % UINT64_C(4);
        v11 = (v8) % UINT64_C(4);
        v12 = v0.data[v11];
        v13 = mk_i_narrow((uint64_t)(v12) & (uint64_t)(v2), 64);
        v14 = (v8) % UINT64_C(4);
        v15 = v1.data[v14];
        v16 = mk_i_narrow(~(uint64_t)(v2), 64);
        v17 = mk_i_narrow((uint64_t)(v15) & (uint64_t)(v16), 64);
        v18 = mk_i_narrow((uint64_t)(v13) | (uint64_t)(v17), 64);
        v3.data[v10] = v18;
    }
    return v3;
}
static uint64_t mk_fn87(uint64_t v0, uint64_t v1) {
    (void)&v0;
    (void)&v1;
    uint64_t v2;
    (void)&v2;
    uint64_t v3;
    (void)&v3;
    uint64_t v4;
    (void)&v4;
    uint64_t v5;
    (void)&v5;
    uint64_t v6;
    (void)&v6;
    v2 = mk_i_narrow((uint64_t)(v0) ^ (uint64_t)(v1), 64);
    v3 = mk_i_narrow((uint64_t)(UINT64_C(0)) - (uint64_t)(v2), 64);
    v4 = mk_i_narrow((uint64_t)(v2) | (uint64_t)(v3), 64);
    v5 = mk_i_shr(v4, UINT64_C(63), 64, 0);
    v6 = mk_i_narrow((uint64_t)(v5) - (uint64_t)(UINT64_C(1)), 64);
    return v6;
}
static uint8_t mk_fn88(mk_a4_uint64_t v0, mk_a4_uint64_t v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_s8 v13;
    MK_UNUSED_LOCAL uint64_t v2, v3, v4, v5, v7, v8, v9, v10, v11, v12, v14;
    MK_UNUSED_LOCAL uint8_t v6, v15;
    v2 = UINT64_C(0);
    v3 = UINT64_C(0);
    v4 = UINT64_C(4);
    v5 = v3;
    for (;;) {
        v6 = ((uint64_t)(v5) < (uint64_t)(v4));
        if (!(v6)) break;
        v7 = v5;
        v8 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
        v5 = v8;
        v9 = (v7) % UINT64_C(4);
        v10 = v0.data[v9];
        v11 = (v7) % UINT64_C(4);
        v12 = v1.data[v11];
        v13 = mk_fn84(v10, v12, v2);
        v14 = v13.f1;
        v2 = v14;
    }
    v15 = ((v2) == (UINT64_C(1)));
    return v15;
}
static uint8_t mk_fn89(mk_a4_uint64_t v0) {
    (void)&v0;
    MK_UNUSED_LOCAL uint64_t v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11;
    MK_UNUSED_LOCAL uint8_t v12;
    v1 = (UINT64_C(0)) % UINT64_C(4);
    v2 = v0.data[v1];
    v3 = (UINT64_C(1)) % UINT64_C(4);
    v4 = v0.data[v3];
    v5 = mk_i_narrow((uint64_t)(v2) | (uint64_t)(v4), 64);
    v6 = (UINT64_C(2)) % UINT64_C(4);
    v7 = v0.data[v6];
    v8 = mk_i_narrow((uint64_t)(v5) | (uint64_t)(v7), 64);
    v9 = (UINT64_C(3)) % UINT64_C(4);
    v10 = v0.data[v9];
    v11 = mk_i_narrow((uint64_t)(v8) | (uint64_t)(v10), 64);
    v12 = ((v11) == (UINT64_C(0)));
    return v12;
}
static mk_a4_uint64_t mk_fn90(mk_a4_uint64_t v0, mk_a4_uint64_t v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a4_uint64_t v2, v19;
    MK_UNUSED_LOCAL mk_s8 v14;
    MK_UNUSED_LOCAL uint64_t v3, v4, v5, v6, v8, v9, v10, v11, v12, v13, v15, v16, v17, v18;
    MK_UNUSED_LOCAL uint8_t v7;
    v2 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v3 = UINT64_C(0);
    v4 = UINT64_C(0);
    v5 = UINT64_C(4);
    v6 = v4;
    for (;;) {
        v7 = ((uint64_t)(v6) < (uint64_t)(v5));
        if (!(v7)) break;
        v8 = v6;
        v9 = mk_i_narrow((uint64_t)(v6) + (uint64_t)(UINT64_C(1)), 64);
        v6 = v9;
        v10 = (v8) % UINT64_C(4);
        v11 = v0.data[v10];
        v12 = (v8) % UINT64_C(4);
        v13 = v1.data[v12];
        v14 = mk_fn84(v11, v13, v3);
        v15 = v14.f0;
        v16 = v14.f1;
        v17 = (v8) % UINT64_C(4);
        v2.data[v17] = v15;
        v3 = v16;
    }
    v18 = mk_i_narrow((uint64_t)(UINT64_C(0)) - (uint64_t)(v3), 64);
    v19 = mk_fn86(v0, v2, v18);
    return v19;
}
static mk_a4_uint64_t mk_fn91(mk_a4_uint64_t v0, mk_a4_uint64_t v1, mk_a4_uint64_t v2) {
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_a4_uint64_t v3, v19, v38;
    MK_UNUSED_LOCAL mk_s8 v15, v31, v35;
    MK_UNUSED_LOCAL uint64_t v4, v5, v6, v7, v9, v10, v11, v12, v13, v14, v16, v17, v18, v20, v21, v22;
    MK_UNUSED_LOCAL uint64_t v23, v25, v26, v27, v28, v29, v30, v32, v33, v34, v36, v37;
    MK_UNUSED_LOCAL uint8_t v8, v24;
    v3 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v4 = UINT64_C(0);
    v5 = UINT64_C(0);
    v6 = UINT64_C(4);
    v7 = v5;
    for (;;) {
        v8 = ((uint64_t)(v7) < (uint64_t)(v6));
        if (!(v8)) break;
        v9 = v7;
        v10 = mk_i_narrow((uint64_t)(v7) + (uint64_t)(UINT64_C(1)), 64);
        v7 = v10;
        v11 = (v9) % UINT64_C(4);
        v12 = v0.data[v11];
        v13 = (v9) % UINT64_C(4);
        v14 = v1.data[v13];
        v15 = mk_fn83(v12, v14, v4);
        v16 = v15.f0;
        v17 = v15.f1;
        v18 = (v9) % UINT64_C(4);
        v3.data[v18] = v16;
        v4 = v17;
    }
    v19 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v20 = UINT64_C(0);
    v21 = UINT64_C(0);
    v22 = UINT64_C(4);
    v23 = v21;
    for (;;) {
        v24 = ((uint64_t)(v23) < (uint64_t)(v22));
        if (!(v24)) break;
        v25 = v23;
        v26 = mk_i_narrow((uint64_t)(v23) + (uint64_t)(UINT64_C(1)), 64);
        v23 = v26;
        v27 = (v25) % UINT64_C(4);
        v28 = v3.data[v27];
        v29 = (v25) % UINT64_C(4);
        v30 = v2.data[v29];
        v31 = mk_fn84(v28, v30, v20);
        v32 = v31.f0;
        v33 = v31.f1;
        v34 = (v25) % UINT64_C(4);
        v19.data[v34] = v32;
        v20 = v33;
    }
    v35 = mk_fn84(v4, UINT64_C(0), v20);
    v36 = v35.f1;
    v37 = mk_i_narrow((uint64_t)(UINT64_C(0)) - (uint64_t)(v36), 64);
    v38 = mk_fn86(v3, v19, v37);
    return v38;
}
static mk_a4_uint64_t mk_fn92(mk_a4_uint64_t v0, mk_a4_uint64_t v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a4_uint64_t v162;
    MK_UNUSED_LOCAL mk_s8 v18, v21, v24, v27, v30, v33, v36, v39, v42, v46, v49, v52, v55, v58, v61, v64;
    MK_UNUSED_LOCAL mk_s8 v67, v70, v74, v77, v80, v83, v86, v89, v92, v95, v98, v102, v105, v108, v111, v114;
    MK_UNUSED_LOCAL mk_s8 v117, v120, v123, v126, v130, v133, v136, v139, v142;
    MK_UNUSED_LOCAL uint64_t v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17;
    MK_UNUSED_LOCAL uint64_t v19, v20, v22, v23, v25, v26, v28, v29, v31, v32, v34, v35, v37, v38, v40, v41;
    MK_UNUSED_LOCAL uint64_t v43, v44, v45, v47, v48, v50, v51, v53, v54, v56, v57, v59, v60, v62, v63, v65;
    MK_UNUSED_LOCAL uint64_t v66, v68, v69, v71, v72, v73, v75, v76, v78, v79, v81, v82, v84, v85, v87, v88;
    MK_UNUSED_LOCAL uint64_t v90, v91, v93, v94, v96, v97, v99, v100, v101, v103, v104, v106, v107, v109, v110, v112;
    MK_UNUSED_LOCAL uint64_t v113, v115, v116, v118, v119, v121, v122, v124, v125, v127, v128, v129, v131, v132, v134, v135;
    MK_UNUSED_LOCAL uint64_t v137, v138, v140, v141, v143, v144, v145, v146, v147, v148, v149, v150, v151, v152, v153, v154;
    MK_UNUSED_LOCAL uint64_t v155, v156, v157, v158, v159, v160, v161;
    v2 = (UINT64_C(0)) % UINT64_C(4);
    v3 = v0.data[v2];
    v4 = (UINT64_C(1)) % UINT64_C(4);
    v5 = v0.data[v4];
    v6 = (UINT64_C(2)) % UINT64_C(4);
    v7 = v0.data[v6];
    v8 = (UINT64_C(3)) % UINT64_C(4);
    v9 = v0.data[v8];
    v10 = (UINT64_C(0)) % UINT64_C(4);
    v11 = v1.data[v10];
    v12 = (UINT64_C(1)) % UINT64_C(4);
    v13 = v1.data[v12];
    v14 = (UINT64_C(2)) % UINT64_C(4);
    v15 = v1.data[v14];
    v16 = (UINT64_C(3)) % UINT64_C(4);
    v17 = v1.data[v16];
    v18 = mk_fn85(UINT64_C(0), v3, v11, UINT64_C(0));
    v19 = v18.f0;
    v20 = v18.f1;
    v21 = mk_fn85(UINT64_C(0), v5, v11, v20);
    v22 = v21.f0;
    v23 = v21.f1;
    v24 = mk_fn85(UINT64_C(0), v7, v11, v23);
    v25 = v24.f0;
    v26 = v24.f1;
    v27 = mk_fn85(UINT64_C(0), v9, v11, v26);
    v28 = v27.f0;
    v29 = v27.f1;
    v30 = mk_fn83(UINT64_C(0), v29, UINT64_C(0));
    v31 = v30.f0;
    v32 = v30.f1;
    v33 = mk_fn85(v22, v19, UINT64_C(4294967295), v19);
    v34 = v33.f0;
    v35 = v33.f1;
    v36 = mk_fn83(v25, v35, UINT64_C(0));
    v37 = v36.f0;
    v38 = v36.f1;
    v39 = mk_fn85(v28, v19, UINT64_C(18446744069414584321), v38);
    v40 = v39.f0;
    v41 = v39.f1;
    v42 = mk_fn83(v31, v41, UINT64_C(0));
    v43 = v42.f0;
    v44 = v42.f1;
    v45 = mk_i_narrow((uint64_t)(v32) + (uint64_t)(v44), 64);
    v46 = mk_fn85(v34, v3, v13, UINT64_C(0));
    v47 = v46.f0;
    v48 = v46.f1;
    v49 = mk_fn85(v37, v5, v13, v48);
    v50 = v49.f0;
    v51 = v49.f1;
    v52 = mk_fn85(v40, v7, v13, v51);
    v53 = v52.f0;
    v54 = v52.f1;
    v55 = mk_fn85(v43, v9, v13, v54);
    v56 = v55.f0;
    v57 = v55.f1;
    v58 = mk_fn83(v45, v57, UINT64_C(0));
    v59 = v58.f0;
    v60 = v58.f1;
    v61 = mk_fn85(v50, v47, UINT64_C(4294967295), v47);
    v62 = v61.f0;
    v63 = v61.f1;
    v64 = mk_fn83(v53, v63, UINT64_C(0));
    v65 = v64.f0;
    v66 = v64.f1;
    v67 = mk_fn85(v56, v47, UINT64_C(18446744069414584321), v66);
    v68 = v67.f0;
    v69 = v67.f1;
    v70 = mk_fn83(v59, v69, UINT64_C(0));
    v71 = v70.f0;
    v72 = v70.f1;
    v73 = mk_i_narrow((uint64_t)(v60) + (uint64_t)(v72), 64);
    v74 = mk_fn85(v62, v3, v15, UINT64_C(0));
    v75 = v74.f0;
    v76 = v74.f1;
    v77 = mk_fn85(v65, v5, v15, v76);
    v78 = v77.f0;
    v79 = v77.f1;
    v80 = mk_fn85(v68, v7, v15, v79);
    v81 = v80.f0;
    v82 = v80.f1;
    v83 = mk_fn85(v71, v9, v15, v82);
    v84 = v83.f0;
    v85 = v83.f1;
    v86 = mk_fn83(v73, v85, UINT64_C(0));
    v87 = v86.f0;
    v88 = v86.f1;
    v89 = mk_fn85(v78, v75, UINT64_C(4294967295), v75);
    v90 = v89.f0;
    v91 = v89.f1;
    v92 = mk_fn83(v81, v91, UINT64_C(0));
    v93 = v92.f0;
    v94 = v92.f1;
    v95 = mk_fn85(v84, v75, UINT64_C(18446744069414584321), v94);
    v96 = v95.f0;
    v97 = v95.f1;
    v98 = mk_fn83(v87, v97, UINT64_C(0));
    v99 = v98.f0;
    v100 = v98.f1;
    v101 = mk_i_narrow((uint64_t)(v88) + (uint64_t)(v100), 64);
    v102 = mk_fn85(v90, v3, v17, UINT64_C(0));
    v103 = v102.f0;
    v104 = v102.f1;
    v105 = mk_fn85(v93, v5, v17, v104);
    v106 = v105.f0;
    v107 = v105.f1;
    v108 = mk_fn85(v96, v7, v17, v107);
    v109 = v108.f0;
    v110 = v108.f1;
    v111 = mk_fn85(v99, v9, v17, v110);
    v112 = v111.f0;
    v113 = v111.f1;
    v114 = mk_fn83(v101, v113, UINT64_C(0));
    v115 = v114.f0;
    v116 = v114.f1;
    v117 = mk_fn85(v106, v103, UINT64_C(4294967295), v103);
    v118 = v117.f0;
    v119 = v117.f1;
    v120 = mk_fn83(v109, v119, UINT64_C(0));
    v121 = v120.f0;
    v122 = v120.f1;
    v123 = mk_fn85(v112, v103, UINT64_C(18446744069414584321), v122);
    v124 = v123.f0;
    v125 = v123.f1;
    v126 = mk_fn83(v115, v125, UINT64_C(0));
    v127 = v126.f0;
    v128 = v126.f1;
    v129 = mk_i_narrow((uint64_t)(v116) + (uint64_t)(v128), 64);
    v130 = mk_fn84(v118, UINT64_C(18446744073709551615), UINT64_C(0));
    v131 = v130.f0;
    v132 = v130.f1;
    v133 = mk_fn84(v121, UINT64_C(4294967295), v132);
    v134 = v133.f0;
    v135 = v133.f1;
    v136 = mk_fn84(v124, UINT64_C(0), v135);
    v137 = v136.f0;
    v138 = v136.f1;
    v139 = mk_fn84(v127, UINT64_C(18446744069414584321), v138);
    v140 = v139.f0;
    v141 = v139.f1;
    v142 = mk_fn84(v129, UINT64_C(0), v141);
    v143 = v142.f0;
    v144 = v142.f1;
    v145 = mk_i_narrow((uint64_t)(UINT64_C(0)) - (uint64_t)(v144), 64);
    v146 = mk_i_narrow((uint64_t)(v118) & (uint64_t)(v145), 64);
    v147 = mk_i_narrow(~(uint64_t)(v145), 64);
    v148 = mk_i_narrow((uint64_t)(v131) & (uint64_t)(v147), 64);
    v149 = mk_i_narrow((uint64_t)(v146) | (uint64_t)(v148), 64);
    v150 = mk_i_narrow((uint64_t)(v121) & (uint64_t)(v145), 64);
    v151 = v147;
    v152 = mk_i_narrow((uint64_t)(v134) & (uint64_t)(v151), 64);
    v153 = mk_i_narrow((uint64_t)(v150) | (uint64_t)(v152), 64);
    v154 = mk_i_narrow((uint64_t)(v124) & (uint64_t)(v145), 64);
    v155 = v147;
    v156 = mk_i_narrow((uint64_t)(v137) & (uint64_t)(v155), 64);
    v157 = mk_i_narrow((uint64_t)(v154) | (uint64_t)(v156), 64);
    v158 = mk_i_narrow((uint64_t)(v127) & (uint64_t)(v145), 64);
    v159 = mk_i_narrow(~(uint64_t)(v145), 64);
    v160 = mk_i_narrow((uint64_t)(v140) & (uint64_t)(v159), 64);
    v161 = mk_i_narrow((uint64_t)(v158) | (uint64_t)(v160), 64);
    v162 = (mk_a4_uint64_t){ .data = { v149, v153, v157, v161 } };
    return v162;
}
static mk_a4_uint64_t mk_fn93(mk_a4_uint64_t v0, mk_a4_uint64_t v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a4_uint64_t v178;
    MK_UNUSED_LOCAL mk_s8 v18, v21, v24, v27, v30, v34, v37, v40, v43, v46, v50, v53, v56, v59, v62, v66;
    MK_UNUSED_LOCAL mk_s8 v69, v72, v75, v78, v82, v85, v88, v91, v94, v98, v101, v104, v107, v110, v114, v117;
    MK_UNUSED_LOCAL mk_s8 v120, v123, v126, v130, v133, v136, v139, v142, v146, v149, v152, v155, v158;
    MK_UNUSED_LOCAL uint64_t v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17;
    MK_UNUSED_LOCAL uint64_t v19, v20, v22, v23, v25, v26, v28, v29, v31, v32, v33, v35, v36, v38, v39, v41;
    MK_UNUSED_LOCAL uint64_t v42, v44, v45, v47, v48, v49, v51, v52, v54, v55, v57, v58, v60, v61, v63, v64;
    MK_UNUSED_LOCAL uint64_t v65, v67, v68, v70, v71, v73, v74, v76, v77, v79, v80, v81, v83, v84, v86, v87;
    MK_UNUSED_LOCAL uint64_t v89, v90, v92, v93, v95, v96, v97, v99, v100, v102, v103, v105, v106, v108, v109, v111;
    MK_UNUSED_LOCAL uint64_t v112, v113, v115, v116, v118, v119, v121, v122, v124, v125, v127, v128, v129, v131, v132, v134;
    MK_UNUSED_LOCAL uint64_t v135, v137, v138, v140, v141, v143, v144, v145, v147, v148, v150, v151, v153, v154, v156, v157;
    MK_UNUSED_LOCAL uint64_t v159, v160, v161, v162, v163, v164, v165, v166, v167, v168, v169, v170, v171, v172, v173, v174;
    MK_UNUSED_LOCAL uint64_t v175, v176, v177;
    v2 = (UINT64_C(0)) % UINT64_C(4);
    v3 = v0.data[v2];
    v4 = (UINT64_C(1)) % UINT64_C(4);
    v5 = v0.data[v4];
    v6 = (UINT64_C(2)) % UINT64_C(4);
    v7 = v0.data[v6];
    v8 = (UINT64_C(3)) % UINT64_C(4);
    v9 = v0.data[v8];
    v10 = (UINT64_C(0)) % UINT64_C(4);
    v11 = v1.data[v10];
    v12 = (UINT64_C(1)) % UINT64_C(4);
    v13 = v1.data[v12];
    v14 = (UINT64_C(2)) % UINT64_C(4);
    v15 = v1.data[v14];
    v16 = (UINT64_C(3)) % UINT64_C(4);
    v17 = v1.data[v16];
    v18 = mk_fn85(UINT64_C(0), v3, v11, UINT64_C(0));
    v19 = v18.f0;
    v20 = v18.f1;
    v21 = mk_fn85(UINT64_C(0), v5, v11, v20);
    v22 = v21.f0;
    v23 = v21.f1;
    v24 = mk_fn85(UINT64_C(0), v7, v11, v23);
    v25 = v24.f0;
    v26 = v24.f1;
    v27 = mk_fn85(UINT64_C(0), v9, v11, v26);
    v28 = v27.f0;
    v29 = v27.f1;
    v30 = mk_fn83(UINT64_C(0), v29, UINT64_C(0));
    v31 = v30.f0;
    v32 = v30.f1;
    v33 = mk_i_narrow((uint64_t)(v19) * (uint64_t)(UINT64_C(14758798090332847183)), 64);
    v34 = mk_fn85(v19, v33, UINT64_C(17562291160714782033), UINT64_C(0));
    v35 = v34.f0;
    v36 = v34.f1;
    v37 = mk_fn85(v22, v33, UINT64_C(13611842547513532036), v36);
    v38 = v37.f0;
    v39 = v37.f1;
    v40 = mk_fn85(v25, v33, UINT64_C(18446744073709551615), v39);
    v41 = v40.f0;
    v42 = v40.f1;
    v43 = mk_fn85(v28, v33, UINT64_C(18446744069414584320), v42);
    v44 = v43.f0;
    v45 = v43.f1;
    v46 = mk_fn83(v31, v45, UINT64_C(0));
    v47 = v46.f0;
    v48 = v46.f1;
    v49 = mk_i_narrow((uint64_t)(v32) + (uint64_t)(v48), 64);
    v50 = mk_fn85(v38, v3, v13, UINT64_C(0));
    v51 = v50.f0;
    v52 = v50.f1;
    v53 = mk_fn85(v41, v5, v13, v52);
    v54 = v53.f0;
    v55 = v53.f1;
    v56 = mk_fn85(v44, v7, v13, v55);
    v57 = v56.f0;
    v58 = v56.f1;
    v59 = mk_fn85(v47, v9, v13, v58);
    v60 = v59.f0;
    v61 = v59.f1;
    v62 = mk_fn83(v49, v61, UINT64_C(0));
    v63 = v62.f0;
    v64 = v62.f1;
    v65 = mk_i_narrow((uint64_t)(v51) * (uint64_t)(UINT64_C(14758798090332847183)), 64);
    v66 = mk_fn85(v51, v65, UINT64_C(17562291160714782033), UINT64_C(0));
    v67 = v66.f0;
    v68 = v66.f1;
    v69 = mk_fn85(v54, v65, UINT64_C(13611842547513532036), v68);
    v70 = v69.f0;
    v71 = v69.f1;
    v72 = mk_fn85(v57, v65, UINT64_C(18446744073709551615), v71);
    v73 = v72.f0;
    v74 = v72.f1;
    v75 = mk_fn85(v60, v65, UINT64_C(18446744069414584320), v74);
    v76 = v75.f0;
    v77 = v75.f1;
    v78 = mk_fn83(v63, v77, UINT64_C(0));
    v79 = v78.f0;
    v80 = v78.f1;
    v81 = mk_i_narrow((uint64_t)(v64) + (uint64_t)(v80), 64);
    v82 = mk_fn85(v70, v3, v15, UINT64_C(0));
    v83 = v82.f0;
    v84 = v82.f1;
    v85 = mk_fn85(v73, v5, v15, v84);
    v86 = v85.f0;
    v87 = v85.f1;
    v88 = mk_fn85(v76, v7, v15, v87);
    v89 = v88.f0;
    v90 = v88.f1;
    v91 = mk_fn85(v79, v9, v15, v90);
    v92 = v91.f0;
    v93 = v91.f1;
    v94 = mk_fn83(v81, v93, UINT64_C(0));
    v95 = v94.f0;
    v96 = v94.f1;
    v97 = mk_i_narrow((uint64_t)(v83) * (uint64_t)(UINT64_C(14758798090332847183)), 64);
    v98 = mk_fn85(v83, v97, UINT64_C(17562291160714782033), UINT64_C(0));
    v99 = v98.f0;
    v100 = v98.f1;
    v101 = mk_fn85(v86, v97, UINT64_C(13611842547513532036), v100);
    v102 = v101.f0;
    v103 = v101.f1;
    v104 = mk_fn85(v89, v97, UINT64_C(18446744073709551615), v103);
    v105 = v104.f0;
    v106 = v104.f1;
    v107 = mk_fn85(v92, v97, UINT64_C(18446744069414584320), v106);
    v108 = v107.f0;
    v109 = v107.f1;
    v110 = mk_fn83(v95, v109, UINT64_C(0));
    v111 = v110.f0;
    v112 = v110.f1;
    v113 = mk_i_narrow((uint64_t)(v96) + (uint64_t)(v112), 64);
    v114 = mk_fn85(v102, v3, v17, UINT64_C(0));
    v115 = v114.f0;
    v116 = v114.f1;
    v117 = mk_fn85(v105, v5, v17, v116);
    v118 = v117.f0;
    v119 = v117.f1;
    v120 = mk_fn85(v108, v7, v17, v119);
    v121 = v120.f0;
    v122 = v120.f1;
    v123 = mk_fn85(v111, v9, v17, v122);
    v124 = v123.f0;
    v125 = v123.f1;
    v126 = mk_fn83(v113, v125, UINT64_C(0));
    v127 = v126.f0;
    v128 = v126.f1;
    v129 = mk_i_narrow((uint64_t)(v115) * (uint64_t)(UINT64_C(14758798090332847183)), 64);
    v130 = mk_fn85(v115, v129, UINT64_C(17562291160714782033), UINT64_C(0));
    v131 = v130.f0;
    v132 = v130.f1;
    v133 = mk_fn85(v118, v129, UINT64_C(13611842547513532036), v132);
    v134 = v133.f0;
    v135 = v133.f1;
    v136 = mk_fn85(v121, v129, UINT64_C(18446744073709551615), v135);
    v137 = v136.f0;
    v138 = v136.f1;
    v139 = mk_fn85(v124, v129, UINT64_C(18446744069414584320), v138);
    v140 = v139.f0;
    v141 = v139.f1;
    v142 = mk_fn83(v127, v141, UINT64_C(0));
    v143 = v142.f0;
    v144 = v142.f1;
    v145 = mk_i_narrow((uint64_t)(v128) + (uint64_t)(v144), 64);
    v146 = mk_fn84(v134, UINT64_C(17562291160714782033), UINT64_C(0));
    v147 = v146.f0;
    v148 = v146.f1;
    v149 = mk_fn84(v137, UINT64_C(13611842547513532036), v148);
    v150 = v149.f0;
    v151 = v149.f1;
    v152 = mk_fn84(v140, UINT64_C(18446744073709551615), v151);
    v153 = v152.f0;
    v154 = v152.f1;
    v155 = mk_fn84(v143, UINT64_C(18446744069414584320), v154);
    v156 = v155.f0;
    v157 = v155.f1;
    v158 = mk_fn84(v145, UINT64_C(0), v157);
    v159 = v158.f0;
    v160 = v158.f1;
    v161 = mk_i_narrow((uint64_t)(UINT64_C(0)) - (uint64_t)(v160), 64);
    v162 = mk_i_narrow((uint64_t)(v134) & (uint64_t)(v161), 64);
    v163 = mk_i_narrow(~(uint64_t)(v161), 64);
    v164 = mk_i_narrow((uint64_t)(v147) & (uint64_t)(v163), 64);
    v165 = mk_i_narrow((uint64_t)(v162) | (uint64_t)(v164), 64);
    v166 = mk_i_narrow((uint64_t)(v137) & (uint64_t)(v161), 64);
    v167 = v163;
    v168 = mk_i_narrow((uint64_t)(v150) & (uint64_t)(v167), 64);
    v169 = mk_i_narrow((uint64_t)(v166) | (uint64_t)(v168), 64);
    v170 = mk_i_narrow((uint64_t)(v140) & (uint64_t)(v161), 64);
    v171 = v163;
    v172 = mk_i_narrow((uint64_t)(v153) & (uint64_t)(v171), 64);
    v173 = mk_i_narrow((uint64_t)(v170) | (uint64_t)(v172), 64);
    v174 = mk_i_narrow((uint64_t)(v143) & (uint64_t)(v161), 64);
    v175 = mk_i_narrow(~(uint64_t)(v161), 64);
    v176 = mk_i_narrow((uint64_t)(v156) & (uint64_t)(v175), 64);
    v177 = mk_i_narrow((uint64_t)(v174) | (uint64_t)(v176), 64);
    v178 = (mk_a4_uint64_t){ .data = { v165, v169, v173, v177 } };
    return v178;
}
static mk_a4_uint64_t mk_fn94(mk_a4_uint64_t v0, mk_a4_uint64_t v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a4_uint64_t v62;
    MK_UNUSED_LOCAL mk_s8 v6, v13, v20, v27, v30, v33, v36, v39, v42;
    MK_UNUSED_LOCAL uint64_t v2, v3, v4, v5, v7, v8, v9, v10, v11, v12, v14, v15, v16, v17, v18, v19;
    MK_UNUSED_LOCAL uint64_t v21, v22, v23, v24, v25, v26, v28, v29, v31, v32, v34, v35, v37, v38, v40, v41;
    MK_UNUSED_LOCAL uint64_t v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58;
    MK_UNUSED_LOCAL uint64_t v59, v60, v61;
    v2 = (UINT64_C(0)) % UINT64_C(4);
    v3 = v0.data[v2];
    v4 = (UINT64_C(0)) % UINT64_C(4);
    v5 = v1.data[v4];
    v6 = mk_fn83(v3, v5, UINT64_C(0));
    v7 = v6.f0;
    v8 = v6.f1;
    v9 = (UINT64_C(1)) % UINT64_C(4);
    v10 = v0.data[v9];
    v11 = (UINT64_C(1)) % UINT64_C(4);
    v12 = v1.data[v11];
    v13 = mk_fn83(v10, v12, v8);
    v14 = v13.f0;
    v15 = v13.f1;
    v16 = (UINT64_C(2)) % UINT64_C(4);
    v17 = v0.data[v16];
    v18 = (UINT64_C(2)) % UINT64_C(4);
    v19 = v1.data[v18];
    v20 = mk_fn83(v17, v19, v15);
    v21 = v20.f0;
    v22 = v20.f1;
    v23 = (UINT64_C(3)) % UINT64_C(4);
    v24 = v0.data[v23];
    v25 = (UINT64_C(3)) % UINT64_C(4);
    v26 = v1.data[v25];
    v27 = mk_fn83(v24, v26, v22);
    v28 = v27.f0;
    v29 = v27.f1;
    v30 = mk_fn84(v7, UINT64_C(18446744073709551615), UINT64_C(0));
    v31 = v30.f0;
    v32 = v30.f1;
    v33 = mk_fn84(v14, UINT64_C(4294967295), v32);
    v34 = v33.f0;
    v35 = v33.f1;
    v36 = mk_fn84(v21, UINT64_C(0), v35);
    v37 = v36.f0;
    v38 = v36.f1;
    v39 = mk_fn84(v28, UINT64_C(18446744069414584321), v38);
    v40 = v39.f0;
    v41 = v39.f1;
    v42 = mk_fn84(v29, UINT64_C(0), v41);
    v43 = v42.f0;
    v44 = v42.f1;
    v45 = mk_i_narrow((uint64_t)(UINT64_C(0)) - (uint64_t)(v44), 64);
    v46 = mk_i_narrow((uint64_t)(v7) & (uint64_t)(v45), 64);
    v47 = mk_i_narrow(~(uint64_t)(v45), 64);
    v48 = mk_i_narrow((uint64_t)(v31) & (uint64_t)(v47), 64);
    v49 = mk_i_narrow((uint64_t)(v46) | (uint64_t)(v48), 64);
    v50 = mk_i_narrow((uint64_t)(v14) & (uint64_t)(v45), 64);
    v51 = v47;
    v52 = mk_i_narrow((uint64_t)(v34) & (uint64_t)(v51), 64);
    v53 = mk_i_narrow((uint64_t)(v50) | (uint64_t)(v52), 64);
    v54 = mk_i_narrow((uint64_t)(v21) & (uint64_t)(v45), 64);
    v55 = v47;
    v56 = mk_i_narrow((uint64_t)(v37) & (uint64_t)(v55), 64);
    v57 = mk_i_narrow((uint64_t)(v54) | (uint64_t)(v56), 64);
    v58 = mk_i_narrow((uint64_t)(v28) & (uint64_t)(v45), 64);
    v59 = mk_i_narrow(~(uint64_t)(v45), 64);
    v60 = mk_i_narrow((uint64_t)(v40) & (uint64_t)(v59), 64);
    v61 = mk_i_narrow((uint64_t)(v58) | (uint64_t)(v60), 64);
    v62 = (mk_a4_uint64_t){ .data = { v49, v53, v57, v61 } };
    return v62;
}
static mk_a4_uint64_t mk_fn95(mk_a4_uint64_t v0, mk_a4_uint64_t v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a4_uint64_t v45;
    MK_UNUSED_LOCAL mk_s8 v6, v13, v20, v27, v31, v35, v38, v42;
    MK_UNUSED_LOCAL uint64_t v2, v3, v4, v5, v7, v8, v9, v10, v11, v12, v14, v15, v16, v17, v18, v19;
    MK_UNUSED_LOCAL uint64_t v21, v22, v23, v24, v25, v26, v28, v29, v30, v32, v33, v34, v36, v37, v39, v40;
    MK_UNUSED_LOCAL uint64_t v41, v43, v44;
    v2 = (UINT64_C(0)) % UINT64_C(4);
    v3 = v0.data[v2];
    v4 = (UINT64_C(0)) % UINT64_C(4);
    v5 = v1.data[v4];
    v6 = mk_fn84(v3, v5, UINT64_C(0));
    v7 = v6.f0;
    v8 = v6.f1;
    v9 = (UINT64_C(1)) % UINT64_C(4);
    v10 = v0.data[v9];
    v11 = (UINT64_C(1)) % UINT64_C(4);
    v12 = v1.data[v11];
    v13 = mk_fn84(v10, v12, v8);
    v14 = v13.f0;
    v15 = v13.f1;
    v16 = (UINT64_C(2)) % UINT64_C(4);
    v17 = v0.data[v16];
    v18 = (UINT64_C(2)) % UINT64_C(4);
    v19 = v1.data[v18];
    v20 = mk_fn84(v17, v19, v15);
    v21 = v20.f0;
    v22 = v20.f1;
    v23 = (UINT64_C(3)) % UINT64_C(4);
    v24 = v0.data[v23];
    v25 = (UINT64_C(3)) % UINT64_C(4);
    v26 = v1.data[v25];
    v27 = mk_fn84(v24, v26, v22);
    v28 = v27.f0;
    v29 = v27.f1;
    v30 = mk_i_narrow((uint64_t)(UINT64_C(0)) - (uint64_t)(v29), 64);
    v31 = mk_fn83(v7, v30, UINT64_C(0));
    v32 = v31.f0;
    v33 = v31.f1;
    v34 = mk_i_narrow((uint64_t)(UINT64_C(4294967295)) & (uint64_t)(v30), 64);
    v35 = mk_fn83(v14, v34, v33);
    v36 = v35.f0;
    v37 = v35.f1;
    v38 = mk_fn83(v21, UINT64_C(0), v37);
    v39 = v38.f0;
    v40 = v38.f1;
    v41 = mk_i_narrow((uint64_t)(UINT64_C(18446744069414584321)) & (uint64_t)(v30), 64);
    v42 = mk_fn83(v28, v41, v40);
    v43 = v42.f0;
    v44 = v42.f1;
    v45 = (mk_a4_uint64_t){ .data = { v32, v36, v39, v43 } };
    return v45;
}
static mk_a4_uint64_t mk_fn96(mk_a4_uint64_t v0) {
    (void)&v0;
    MK_UNUSED_LOCAL mk_a4_uint64_t v182;
    MK_UNUSED_LOCAL mk_s8 v9, v12, v15, v18, v21, v24, v44, v47, v50, v53, v56, v59, v62, v65, v68, v71;
    MK_UNUSED_LOCAL mk_s8 v74, v77, v80, v83, v86, v89, v92, v95, v98, v102, v105, v108, v111, v114, v117, v121;
    MK_UNUSED_LOCAL mk_s8 v124, v127, v130, v133, v137, v140, v143, v146, v150, v153, v156, v159, v162;
    MK_UNUSED_LOCAL uint64_t v1, v2, v3, v4, v5, v6, v7, v8, v10, v11, v13, v14, v16, v17, v19, v20;
    MK_UNUSED_LOCAL uint64_t v22, v23, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38;
    MK_UNUSED_LOCAL uint64_t v39, v40, v41, v42, v43, v45, v46, v48, v49, v51, v52, v54, v55, v57, v58, v60;
    MK_UNUSED_LOCAL uint64_t v61, v63, v64, v66, v67, v69, v70, v72, v73, v75, v76, v78, v79, v81, v82, v84;
    MK_UNUSED_LOCAL uint64_t v85, v87, v88, v90, v91, v93, v94, v96, v97, v99, v100, v101, v103, v104, v106, v107;
    MK_UNUSED_LOCAL uint64_t v109, v110, v112, v113, v115, v116, v118, v119, v120, v122, v123, v125, v126, v128, v129, v131;
    MK_UNUSED_LOCAL uint64_t v132, v134, v135, v136, v138, v139, v141, v142, v144, v145, v147, v148, v149, v151, v152, v154;
    MK_UNUSED_LOCAL uint64_t v155, v157, v158, v160, v161, v163, v164, v165, v166, v167, v168, v169, v170, v171, v172, v173;
    MK_UNUSED_LOCAL uint64_t v174, v175, v176, v177, v178, v179, v180, v181;
    v1 = (UINT64_C(0)) % UINT64_C(4);
    v2 = v0.data[v1];
    v3 = (UINT64_C(1)) % UINT64_C(4);
    v4 = v0.data[v3];
    v5 = (UINT64_C(2)) % UINT64_C(4);
    v6 = v0.data[v5];
    v7 = (UINT64_C(3)) % UINT64_C(4);
    v8 = v0.data[v7];
    v9 = mk_fn85(UINT64_C(0), v2, v4, UINT64_C(0));
    v10 = v9.f0;
    v11 = v9.f1;
    v12 = mk_fn85(UINT64_C(0), v2, v6, v11);
    v13 = v12.f0;
    v14 = v12.f1;
    v15 = mk_fn85(UINT64_C(0), v2, v8, v14);
    v16 = v15.f0;
    v17 = v15.f1;
    v18 = mk_fn85(v16, v4, v6, UINT64_C(0));
    v19 = v18.f0;
    v20 = v18.f1;
    v21 = mk_fn85(v17, v4, v8, v20);
    v22 = v21.f0;
    v23 = v21.f1;
    v24 = mk_fn85(v23, v6, v8, UINT64_C(0));
    v25 = v24.f0;
    v26 = v24.f1;
    v27 = mk_i_shr(v26, UINT64_C(63), 64, 0);
    v28 = mk_i_narrow((uint64_t)(v26) << ((uint64_t)(UINT64_C(1)) & 63U), 64);
    v29 = mk_i_shr(v25, UINT64_C(63), 64, 0);
    v30 = mk_i_narrow((uint64_t)(v28) | (uint64_t)(v29), 64);
    v31 = mk_i_narrow((uint64_t)(v25) << ((uint64_t)(UINT64_C(1)) & 63U), 64);
    v32 = mk_i_shr(v22, UINT64_C(63), 64, 0);
    v33 = mk_i_narrow((uint64_t)(v31) | (uint64_t)(v32), 64);
    v34 = mk_i_narrow((uint64_t)(v22) << ((uint64_t)(UINT64_C(1)) & 63U), 64);
    v35 = mk_i_shr(v19, UINT64_C(63), 64, 0);
    v36 = mk_i_narrow((uint64_t)(v34) | (uint64_t)(v35), 64);
    v37 = mk_i_narrow((uint64_t)(v19) << ((uint64_t)(UINT64_C(1)) & 63U), 64);
    v38 = mk_i_shr(v13, UINT64_C(63), 64, 0);
    v39 = mk_i_narrow((uint64_t)(v37) | (uint64_t)(v38), 64);
    v40 = mk_i_narrow((uint64_t)(v13) << ((uint64_t)(UINT64_C(1)) & 63U), 64);
    v41 = mk_i_shr(v10, UINT64_C(63), 64, 0);
    v42 = mk_i_narrow((uint64_t)(v40) | (uint64_t)(v41), 64);
    v43 = mk_i_narrow((uint64_t)(v10) << ((uint64_t)(UINT64_C(1)) & 63U), 64);
    v44 = mk_fn85(UINT64_C(0), v2, v2, UINT64_C(0));
    v45 = v44.f0;
    v46 = v44.f1;
    v47 = mk_fn83(UINT64_C(0), v45, UINT64_C(0));
    v48 = v47.f0;
    v49 = v47.f1;
    v50 = mk_fn83(v43, v46, v49);
    v51 = v50.f0;
    v52 = v50.f1;
    v53 = mk_fn85(UINT64_C(0), v4, v4, UINT64_C(0));
    v54 = v53.f0;
    v55 = v53.f1;
    v56 = mk_fn83(v42, v54, v52);
    v57 = v56.f0;
    v58 = v56.f1;
    v59 = mk_fn83(v39, v55, v58);
    v60 = v59.f0;
    v61 = v59.f1;
    v62 = mk_fn85(UINT64_C(0), v6, v6, UINT64_C(0));
    v63 = v62.f0;
    v64 = v62.f1;
    v65 = mk_fn83(v36, v63, v61);
    v66 = v65.f0;
    v67 = v65.f1;
    v68 = mk_fn83(v33, v64, v67);
    v69 = v68.f0;
    v70 = v68.f1;
    v71 = mk_fn85(UINT64_C(0), v8, v8, UINT64_C(0));
    v72 = v71.f0;
    v73 = v71.f1;
    v74 = mk_fn83(v30, v72, v70);
    v75 = v74.f0;
    v76 = v74.f1;
    v77 = mk_fn83(v27, v73, v76);
    v78 = v77.f0;
    v79 = v77.f1;
    v80 = mk_fn85(v51, v48, UINT64_C(4294967295), v48);
    v81 = v80.f0;
    v82 = v80.f1;
    v83 = mk_fn83(v57, v82, UINT64_C(0));
    v84 = v83.f0;
    v85 = v83.f1;
    v86 = mk_fn85(v60, v48, UINT64_C(18446744069414584321), v85);
    v87 = v86.f0;
    v88 = v86.f1;
    v89 = mk_fn83(v66, v88, UINT64_C(0));
    v90 = v89.f0;
    v91 = v89.f1;
    v92 = mk_fn83(v69, v91, UINT64_C(0));
    v93 = v92.f0;
    v94 = v92.f1;
    v95 = mk_fn83(v75, v94, UINT64_C(0));
    v96 = v95.f0;
    v97 = v95.f1;
    v98 = mk_fn83(v78, v97, UINT64_C(0));
    v99 = v98.f0;
    v100 = v98.f1;
    v101 = mk_i_narrow((uint64_t)(UINT64_C(0)) + (uint64_t)(v100), 64);
    v102 = mk_fn85(v84, v81, UINT64_C(4294967295), v81);
    v103 = v102.f0;
    v104 = v102.f1;
    v105 = mk_fn83(v87, v104, UINT64_C(0));
    v106 = v105.f0;
    v107 = v105.f1;
    v108 = mk_fn85(v90, v81, UINT64_C(18446744069414584321), v107);
    v109 = v108.f0;
    v110 = v108.f1;
    v111 = mk_fn83(v93, v110, UINT64_C(0));
    v112 = v111.f0;
    v113 = v111.f1;
    v114 = mk_fn83(v96, v113, UINT64_C(0));
    v115 = v114.f0;
    v116 = v114.f1;
    v117 = mk_fn83(v99, v116, UINT64_C(0));
    v118 = v117.f0;
    v119 = v117.f1;
    v120 = mk_i_narrow((uint64_t)(v101) + (uint64_t)(v119), 64);
    v121 = mk_fn85(v106, v103, UINT64_C(4294967295), v103);
    v122 = v121.f0;
    v123 = v121.f1;
    v124 = mk_fn83(v109, v123, UINT64_C(0));
    v125 = v124.f0;
    v126 = v124.f1;
    v127 = mk_fn85(v112, v103, UINT64_C(18446744069414584321), v126);
    v128 = v127.f0;
    v129 = v127.f1;
    v130 = mk_fn83(v115, v129, UINT64_C(0));
    v131 = v130.f0;
    v132 = v130.f1;
    v133 = mk_fn83(v118, v132, UINT64_C(0));
    v134 = v133.f0;
    v135 = v133.f1;
    v136 = mk_i_narrow((uint64_t)(v120) + (uint64_t)(v135), 64);
    v137 = mk_fn85(v125, v122, UINT64_C(4294967295), v122);
    v138 = v137.f0;
    v139 = v137.f1;
    v140 = mk_fn83(v128, v139, UINT64_C(0));
    v141 = v140.f0;
    v142 = v140.f1;
    v143 = mk_fn85(v131, v122, UINT64_C(18446744069414584321), v142);
    v144 = v143.f0;
    v145 = v143.f1;
    v146 = mk_fn83(v134, v145, UINT64_C(0));
    v147 = v146.f0;
    v148 = v146.f1;
    v149 = mk_i_narrow((uint64_t)(v136) + (uint64_t)(v148), 64);
    v150 = mk_fn84(v138, UINT64_C(18446744073709551615), UINT64_C(0));
    v151 = v150.f0;
    v152 = v150.f1;
    v153 = mk_fn84(v141, UINT64_C(4294967295), v152);
    v154 = v153.f0;
    v155 = v153.f1;
    v156 = mk_fn84(v144, UINT64_C(0), v155);
    v157 = v156.f0;
    v158 = v156.f1;
    v159 = mk_fn84(v147, UINT64_C(18446744069414584321), v158);
    v160 = v159.f0;
    v161 = v159.f1;
    v162 = mk_fn84(v149, UINT64_C(0), v161);
    v163 = v162.f0;
    v164 = v162.f1;
    v165 = mk_i_narrow((uint64_t)(UINT64_C(0)) - (uint64_t)(v164), 64);
    v166 = mk_i_narrow((uint64_t)(v138) & (uint64_t)(v165), 64);
    v167 = mk_i_narrow(~(uint64_t)(v165), 64);
    v168 = mk_i_narrow((uint64_t)(v151) & (uint64_t)(v167), 64);
    v169 = mk_i_narrow((uint64_t)(v166) | (uint64_t)(v168), 64);
    v170 = mk_i_narrow((uint64_t)(v141) & (uint64_t)(v165), 64);
    v171 = v167;
    v172 = mk_i_narrow((uint64_t)(v154) & (uint64_t)(v171), 64);
    v173 = mk_i_narrow((uint64_t)(v170) | (uint64_t)(v172), 64);
    v174 = mk_i_narrow((uint64_t)(v144) & (uint64_t)(v165), 64);
    v175 = v167;
    v176 = mk_i_narrow((uint64_t)(v157) & (uint64_t)(v175), 64);
    v177 = mk_i_narrow((uint64_t)(v174) | (uint64_t)(v176), 64);
    v178 = mk_i_narrow((uint64_t)(v147) & (uint64_t)(v165), 64);
    v179 = mk_i_narrow(~(uint64_t)(v165), 64);
    v180 = mk_i_narrow((uint64_t)(v160) & (uint64_t)(v179), 64);
    v181 = mk_i_narrow((uint64_t)(v178) | (uint64_t)(v180), 64);
    v182 = (mk_a4_uint64_t){ .data = { v169, v173, v177, v181 } };
    return v182;
}
static mk_a4_uint64_t mk_fn97(mk_a4_uint64_t v0) {
    (void)&v0;
    mk_a4_uint64_t v1;
    (void)&v1;
    mk_a4_uint64_t v2;
    (void)&v2;
    v1 = (mk_a4_uint64_t){ .data = { UINT64_C(3), UINT64_C(18446744056529682431), UINT64_C(18446744073709551614), UINT64_C(21474836477) } };
    v2 = mk_fn92(v0, v1);
    return v2;
}
static mk_a4_uint64_t mk_fn98(mk_a4_uint64_t v0) {
    (void)&v0;
    mk_a4_uint64_t v1;
    (void)&v1;
    mk_a4_uint64_t v2;
    (void)&v2;
    v1 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v2 = mk_fn92(v0, v1);
    return v2;
}
static mk_a4_uint64_t mk_fn99(mk_a4_uint64_t v0, mk_a4_uint64_t v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a4_uint64_t v2, v10, v19;
    MK_UNUSED_LOCAL uint32_t v15;
    MK_UNUSED_LOCAL uint64_t v3, v4, v5, v7, v8, v9, v11, v12, v13, v14, v16, v17;
    MK_UNUSED_LOCAL uint8_t v6, v18;
    v2 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v3 = UINT64_C(0);
    v4 = UINT64_C(256);
    v5 = v3;
    for (;;) {
        v6 = ((uint64_t)(v5) < (uint64_t)(v4));
        if (!(v6)) break;
        v7 = v5;
        v8 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
        v5 = v8;
        v9 = mk_i_narrow((uint64_t)(UINT64_C(255)) - (uint64_t)(v7), 64);
        v10 = mk_fn96(v2);
        v2 = v10;
        v11 = mk_i_udivrem(v9, UINT64_C(64), 0);
        v12 = (v11) % UINT64_C(4);
        v13 = v1.data[v12];
        v14 = mk_i_udivrem(v9, UINT64_C(64), 1);
        v15 = mk_i_narrow((uint64_t)(v14), 32);
        v16 = mk_i_shr(v13, v15, 64, 0);
        v17 = mk_i_narrow((uint64_t)(v16) & (uint64_t)(UINT64_C(1)), 64);
        v18 = ((v17) == (UINT64_C(1)));
        if (v18) {
            v19 = mk_fn92(v2, v0);
            v2 = v19;
        }
    }
    return v2;
}
static mk_a4_uint64_t mk_fn100(mk_a4_uint64_t v0) {
    (void)&v0;
    mk_a4_uint64_t v1;
    (void)&v1;
    mk_a4_uint64_t v2;
    (void)&v2;
    v1 = (mk_a4_uint64_t){ .data = { UINT64_C(18446744073709551613), UINT64_C(4294967295), UINT64_C(0), UINT64_C(18446744069414584321) } };
    v2 = mk_fn99(v0, v1);
    return v2;
}
static mk_a4_uint64_t mk_fn101(mk_a4_uint64_t v0) {
    (void)&v0;
    MK_UNUSED_LOCAL mk_a4_uint64_t v1, v2, v3, v4, v5, v6, v7, v8, v9;
    v1 = mk_fn96(v0);
    v2 = mk_fn92(v1, v0);
    v3 = v2;
    v4 = mk_fn94(v0, v0);
    v5 = mk_fn94(v4, v0);
    v6 = v5;
    v7 = mk_fn95(v3, v6);
    v8 = (mk_a4_uint64_t){ .data = { UINT64_C(15608596021259845087), UINT64_C(12461466548982526096), UINT64_C(16546823903870267094), UINT64_C(15866188208926050356) } };
    v9 = mk_fn94(v7, v8);
    return v9;
}
static mk_a4_uint64_t mk_fn102(mk_a4_uint64_t v0) {
    (void)&v0;
    mk_a4_uint64_t v1;
    (void)&v1;
    mk_a4_uint64_t v2;
    (void)&v2;
    v1 = (mk_a4_uint64_t){ .data = { UINT64_C(9449762124159643298), UINT64_C(5087230966250696614), UINT64_C(2901921493521525849), UINT64_C(7413256579398063648) } };
    v2 = mk_fn93(v0, v1);
    return v2;
}
static mk_a4_uint64_t mk_fn103(mk_a4_uint64_t v0, mk_a4_uint64_t v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a4_uint64_t v2, v10, v19;
    MK_UNUSED_LOCAL uint32_t v15;
    MK_UNUSED_LOCAL uint64_t v3, v4, v5, v7, v8, v9, v11, v12, v13, v14, v16, v17;
    MK_UNUSED_LOCAL uint8_t v6, v18;
    v2 = (mk_a4_uint64_t){ .data = { UINT64_C(884452912994769583), UINT64_C(4834901526196019579), UINT64_C(0), UINT64_C(4294967295) } };
    v3 = UINT64_C(0);
    v4 = UINT64_C(256);
    v5 = v3;
    for (;;) {
        v6 = ((uint64_t)(v5) < (uint64_t)(v4));
        if (!(v6)) break;
        v7 = v5;
        v8 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
        v5 = v8;
        v9 = mk_i_narrow((uint64_t)(UINT64_C(255)) - (uint64_t)(v7), 64);
        v10 = mk_fn93(v2, v2);
        v2 = v10;
        v11 = mk_i_udivrem(v9, UINT64_C(64), 0);
        v12 = (v11) % UINT64_C(4);
        v13 = v1.data[v12];
        v14 = mk_i_udivrem(v9, UINT64_C(64), 1);
        v15 = mk_i_narrow((uint64_t)(v14), 32);
        v16 = mk_i_shr(v13, v15, 64, 0);
        v17 = mk_i_narrow((uint64_t)(v16) & (uint64_t)(UINT64_C(1)), 64);
        v18 = ((v17) == (UINT64_C(1)));
        if (v18) {
            v19 = mk_fn93(v2, v0);
            v2 = v19;
        }
    }
    return v2;
}
static mk_a4_uint64_t mk_fn104(mk_a4_uint64_t v0) {
    (void)&v0;
    mk_a4_uint64_t v1;
    (void)&v1;
    mk_a4_uint64_t v2;
    (void)&v2;
    mk_a4_uint64_t v3;
    (void)&v3;
    v1 = mk_fn102(v0);
    v2 = (mk_a4_uint64_t){ .data = { UINT64_C(17562291160714782031), UINT64_C(13611842547513532036), UINT64_C(18446744073709551615), UINT64_C(18446744069414584320) } };
    v3 = mk_fn103(v1, v2);
    return v3;
}
static mk_a4_uint64_t mk_fn105(mk_slice_uint8_t *v0, uint64_t v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a4_uint64_t v2;
    MK_UNUSED_LOCAL uint64_t v3, v4, v5, v7, v8, v9, v10, v11, v12, v14, v15, v16, v17, v18, v19, v20;
    MK_UNUSED_LOCAL uint64_t v21, v23, v24, v25;
    MK_UNUSED_LOCAL uint8_t v6, v13, v22;
    v2 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v3 = UINT64_C(0);
    v4 = UINT64_C(4);
    v5 = v3;
    for (;;) {
        v6 = ((uint64_t)(v5) < (uint64_t)(v4));
        if (!(v6)) break;
        v7 = v5;
        v8 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
        v5 = v8;
        v9 = UINT64_C(0);
        v10 = UINT64_C(0);
        v11 = UINT64_C(8);
        v12 = v10;
        for (;;) {
            v13 = ((uint64_t)(v12) < (uint64_t)(v11));
            if (!(v13)) break;
            v14 = v12;
            v15 = mk_i_narrow((uint64_t)(v12) + (uint64_t)(UINT64_C(1)), 64);
            v12 = v15;
            v16 = mk_i_narrow((uint64_t)(v9) << ((uint64_t)(UINT64_C(8)) & 63U), 64);
            v17 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(UINT64_C(24)), 64);
            v18 = mk_i_narrow((uint64_t)(UINT64_C(8)) * (uint64_t)(v7), 64);
            v19 = mk_i_narrow((uint64_t)(v17) - (uint64_t)(v18), 64);
            v20 = mk_i_narrow((uint64_t)(v19) + (uint64_t)(v14), 64);
            v21 = ((v20) < ((*v0)).len ? (v20) : (v20) % (((*v0)).len + (((*v0)).len == 0)));
            v22 = (*v0).data[v21];
            v23 = mk_i_narrow((uint64_t)(v22), 64);
            v24 = mk_i_narrow((uint64_t)(v16) | (uint64_t)(v23), 64);
            v9 = v24;
        }
        v25 = (v7) % UINT64_C(4);
        v2.data[v25] = v9;
    }
    return v2;
}
static mk_unit mk_fn106(mk_a4_uint64_t v0, mk_slice_uint8_t *v1, uint64_t v2) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL uint32_t v23;
    MK_UNUSED_LOCAL uint64_t v3, v4, v5, v7, v8, v9, v10, v11, v13, v14, v15, v16, v17, v18, v19, v20;
    MK_UNUSED_LOCAL uint64_t v21, v22, v24;
    MK_UNUSED_LOCAL uint8_t v6, v12, v25;
    v3 = UINT64_C(0);
    v4 = UINT64_C(4);
    v5 = v3;
    for (;;) {
        v6 = ((uint64_t)(v5) < (uint64_t)(v4));
        if (!(v6)) break;
        v7 = v5;
        v8 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
        v5 = v8;
        v9 = UINT64_C(0);
        v10 = UINT64_C(8);
        v11 = v9;
        for (;;) {
            v12 = ((uint64_t)(v11) < (uint64_t)(v10));
            if (!(v12)) break;
            v13 = v11;
            v14 = mk_i_narrow((uint64_t)(v11) + (uint64_t)(UINT64_C(1)), 64);
            v11 = v14;
            v15 = mk_i_narrow((uint64_t)(v2) + (uint64_t)(UINT64_C(31)), 64);
            v16 = mk_i_narrow((uint64_t)(UINT64_C(8)) * (uint64_t)(v7), 64);
            v17 = mk_i_narrow((uint64_t)(v15) - (uint64_t)(v16), 64);
            v18 = mk_i_narrow((uint64_t)(v17) - (uint64_t)(v13), 64);
            v19 = ((v18) < ((*v1)).len ? (v18) : (v18) % (((*v1)).len + (((*v1)).len == 0)));
            v20 = (v7) % UINT64_C(4);
            v21 = v0.data[v20];
            v22 = mk_i_narrow((uint64_t)(UINT64_C(8)) * (uint64_t)(v13), 64);
            v23 = mk_i_narrow((uint64_t)(v22), 32);
            v24 = mk_i_shr(v21, v23, 64, 0);
            v25 = mk_i_narrow((uint64_t)(v24), 8);
            (*v1).data[v19] = v25;
        }
    }
    return (mk_unit){0};
}
static uint8_t mk_fn107(mk_a32_uint8_t *v0) {
    (void)&v0;
    MK_UNUSED_LOCAL uint64_t v1, v2, v3, v4, v6, v7, v8, v10, v11;
    MK_UNUSED_LOCAL uint8_t v5, v9, v12;
    v1 = UINT64_C(0);
    v2 = UINT64_C(0);
    v3 = UINT64_C(32);
    v4 = v2;
    for (;;) {
        v5 = ((uint64_t)(v4) < (uint64_t)(v3));
        if (!(v5)) break;
        v6 = v4;
        v7 = mk_i_narrow((uint64_t)(v4) + (uint64_t)(UINT64_C(1)), 64);
        v4 = v7;
        v8 = (v6) % UINT64_C(32);
        v9 = (*v0).data[v8];
        v10 = mk_i_narrow((uint64_t)(v9), 64);
        v11 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(v10), 64);
        v1 = v11;
    }
    v12 = ((v1) == (UINT64_C(0)));
    return v12;
}
static mk_s7 mk_fn108(mk_s7 v0, mk_s7 v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a4_uint64_t v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17;
    MK_UNUSED_LOCAL mk_a4_uint64_t v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33;
    MK_UNUSED_LOCAL mk_a4_uint64_t v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49;
    MK_UNUSED_LOCAL mk_a4_uint64_t v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60, v61, v62, v63, v64, v65;
    MK_UNUSED_LOCAL mk_a4_uint64_t v66, v67, v68, v69, v70, v71, v72, v73, v74, v75, v76, v77, v78;
    MK_UNUSED_LOCAL mk_s7 v79;
    v2 = v0.f0;
    v3 = v1.f0;
    v4 = mk_fn92(v2, v3);
    v5 = v4;
    v6 = v0.f1;
    v7 = v1.f1;
    v8 = mk_fn92(v6, v7);
    v9 = v8;
    v10 = v0.f2;
    v11 = v1.f2;
    v12 = mk_fn92(v10, v11);
    v13 = v12;
    v14 = v0.f0;
    v15 = v0.f1;
    v16 = mk_fn94(v14, v15);
    v17 = v1.f0;
    v18 = v1.f1;
    v19 = mk_fn94(v17, v18);
    v20 = mk_fn92(v16, v19);
    v21 = mk_fn94(v5, v9);
    v22 = mk_fn95(v20, v21);
    v23 = v22;
    v24 = v0.f1;
    v25 = v0.f2;
    v26 = mk_fn94(v24, v25);
    v27 = v1.f1;
    v28 = v1.f2;
    v29 = mk_fn94(v27, v28);
    v30 = mk_fn92(v26, v29);
    v31 = mk_fn94(v9, v13);
    v32 = mk_fn95(v30, v31);
    v33 = v32;
    v34 = v0.f0;
    v35 = v0.f2;
    v36 = mk_fn94(v34, v35);
    v37 = v1.f0;
    v38 = v1.f2;
    v39 = mk_fn94(v37, v38);
    v40 = mk_fn92(v36, v39);
    v41 = mk_fn94(v5, v13);
    v42 = mk_fn95(v40, v41);
    v43 = v42;
    v44 = (mk_a4_uint64_t){ .data = { UINT64_C(15608596021259845087), UINT64_C(12461466548982526096), UINT64_C(16546823903870267094), UINT64_C(15866188208926050356) } };
    v45 = mk_fn92(v44, v13);
    v46 = mk_fn95(v43, v45);
    v47 = v46;
    v48 = mk_fn94(v47, v47);
    v49 = mk_fn94(v48, v47);
    v50 = v49;
    v51 = mk_fn95(v9, v50);
    v52 = v51;
    v53 = mk_fn94(v9, v50);
    v54 = v53;
    v55 = mk_fn94(v13, v13);
    v56 = mk_fn94(v55, v13);
    v57 = v56;
    v58 = (mk_a4_uint64_t){ .data = { UINT64_C(15608596021259845087), UINT64_C(12461466548982526096), UINT64_C(16546823903870267094), UINT64_C(15866188208926050356) } };
    v59 = mk_fn92(v58, v43);
    v60 = mk_fn94(v57, v5);
    v61 = mk_fn95(v59, v60);
    v62 = v61;
    v63 = mk_fn94(v62, v62);
    v64 = mk_fn94(v63, v62);
    v65 = v64;
    v66 = mk_fn94(v5, v5);
    v67 = mk_fn94(v66, v5);
    v68 = mk_fn95(v67, v57);
    v69 = v68;
    v70 = mk_fn92(v54, v23);
    v71 = mk_fn92(v33, v65);
    v72 = mk_fn95(v70, v71);
    v73 = mk_fn92(v54, v52);
    v74 = mk_fn92(v69, v65);
    v75 = mk_fn94(v73, v74);
    v76 = mk_fn92(v52, v33);
    v77 = mk_fn92(v23, v69);
    v78 = mk_fn94(v76, v77);
    v79 = (mk_s7){ v72, v75, v78 };
    return v79;
}
static mk_s7 mk_fn109(mk_s7 v0) {
    (void)&v0;
    MK_UNUSED_LOCAL mk_a4_uint64_t v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16;
    MK_UNUSED_LOCAL mk_a4_uint64_t v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32;
    MK_UNUSED_LOCAL mk_a4_uint64_t v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48;
    MK_UNUSED_LOCAL mk_a4_uint64_t v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60, v61, v62, v63, v64;
    MK_UNUSED_LOCAL mk_a4_uint64_t v65, v66, v67, v68;
    MK_UNUSED_LOCAL mk_s7 v69;
    v1 = v0.f0;
    v2 = mk_fn96(v1);
    v3 = v2;
    v4 = v0.f1;
    v5 = mk_fn96(v4);
    v6 = v5;
    v7 = v0.f2;
    v8 = mk_fn96(v7);
    v9 = v8;
    v10 = v0.f0;
    v11 = v0.f1;
    v12 = mk_fn92(v10, v11);
    v13 = v12;
    v14 = mk_fn94(v13, v13);
    v15 = v14;
    v16 = v0.f0;
    v17 = v0.f2;
    v18 = mk_fn92(v16, v17);
    v19 = v18;
    v20 = mk_fn94(v19, v19);
    v21 = v20;
    v22 = (mk_a4_uint64_t){ .data = { UINT64_C(15608596021259845087), UINT64_C(12461466548982526096), UINT64_C(16546823903870267094), UINT64_C(15866188208926050356) } };
    v23 = mk_fn92(v22, v9);
    v24 = mk_fn95(v23, v21);
    v25 = v24;
    v26 = mk_fn94(v25, v25);
    v27 = mk_fn94(v26, v25);
    v28 = v27;
    v29 = mk_fn95(v6, v28);
    v30 = v29;
    v31 = mk_fn94(v6, v28);
    v32 = v31;
    v33 = mk_fn92(v32, v30);
    v34 = v33;
    v35 = mk_fn92(v30, v15);
    v36 = v35;
    v37 = mk_fn94(v9, v9);
    v38 = mk_fn94(v37, v9);
    v39 = v38;
    v40 = (mk_a4_uint64_t){ .data = { UINT64_C(15608596021259845087), UINT64_C(12461466548982526096), UINT64_C(16546823903870267094), UINT64_C(15866188208926050356) } };
    v41 = mk_fn92(v40, v21);
    v42 = mk_fn94(v39, v3);
    v43 = mk_fn95(v41, v42);
    v44 = v43;
    v45 = mk_fn94(v44, v44);
    v46 = mk_fn94(v45, v44);
    v47 = v46;
    v48 = mk_fn94(v3, v3);
    v49 = mk_fn94(v48, v3);
    v50 = mk_fn95(v49, v39);
    v51 = v50;
    v52 = mk_fn92(v51, v47);
    v53 = mk_fn94(v34, v52);
    v54 = v53;
    v55 = v0.f1;
    v56 = v0.f2;
    v57 = mk_fn92(v55, v56);
    v58 = v57;
    v59 = mk_fn94(v58, v58);
    v60 = v59;
    v61 = mk_fn92(v47, v60);
    v62 = mk_fn95(v36, v61);
    v63 = v62;
    v64 = mk_fn92(v60, v6);
    v65 = v64;
    v66 = mk_fn94(v65, v65);
    v67 = v66;
    v68 = mk_fn94(v67, v67);
    v69 = (mk_s7){ v63, v54, v68 };
    return v69;
}
__attribute__((noinline,used)) mk_s7 mk_fn110(mk_s7 v0, mk_s7 v1, uint64_t v2) {
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_a4_uint64_t v3, v4, v5, v6, v7, v8, v9, v10, v11;
    MK_UNUSED_LOCAL mk_s7 v12;
    v3 = v0.f0;
    v4 = v1.f0;
    v5 = mk_fn86(v3, v4, v2);
    v6 = v0.f1;
    v7 = v1.f1;
    v8 = mk_fn86(v6, v7, v2);
    v9 = v0.f2;
    v10 = v1.f2;
    v11 = mk_fn86(v9, v10, v2);
    v12 = (mk_s7){ v5, v8, v11 };
    return v12;
}
static mk_a16_mk_s7 mk_fn111(mk_s7 v0) {
    (void)&v0;
    MK_UNUSED_LOCAL mk_a16_mk_s7 v5;
    MK_UNUSED_LOCAL mk_a4_uint64_t v1, v2, v3;
    MK_UNUSED_LOCAL mk_s7 v4, v18, v19, v23, v24;
    MK_UNUSED_LOCAL uint64_t v6, v7, v8, v9, v11, v12, v13, v15, v16, v17, v20, v21, v22;
    MK_UNUSED_LOCAL uint8_t v10, v14;
    v1 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v2 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v3 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v4 = (mk_s7){ v1, v2, v3 };
    for (size_t i = 0; i < 16; ++i) {
        v5.data[i] = v4;
    }
    v6 = (UINT64_C(1)) % UINT64_C(16);
    v5.data[v6] = v0;
    v7 = UINT64_C(2);
    v8 = UINT64_C(16);
    v9 = v7;
    for (;;) {
        v10 = ((uint64_t)(v9) < (uint64_t)(v8));
        if (!(v10)) break;
        v11 = v9;
        v12 = mk_i_narrow((uint64_t)(v9) + (uint64_t)(UINT64_C(1)), 64);
        v9 = v12;
        v13 = mk_i_udivrem(v11, UINT64_C(2), 1);
        v14 = ((v13) == (UINT64_C(0)));
        if (v14) {
            v15 = (v11) % UINT64_C(16);
            v16 = mk_i_udivrem(v11, UINT64_C(2), 0);
            v17 = (v16) % UINT64_C(16);
            v18 = v5.data[v17];
            v19 = mk_fn109(v18);
            v5.data[v15] = v19;
        }
        else {
            v20 = (v11) % UINT64_C(16);
            v21 = mk_i_narrow((uint64_t)(v11) - (uint64_t)(UINT64_C(1)), 64);
            v22 = (v21) % UINT64_C(16);
            v23 = v5.data[v22];
            v24 = mk_fn108(v23, v0);
            v5.data[v20] = v24;
        }
    }
    return v5;
}
static uint64_t mk_fn112(mk_a4_uint64_t v0, uint64_t v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL uint32_t v7;
    MK_UNUSED_LOCAL uint64_t v2, v3, v4, v5, v6, v8, v9, v10;
    v2 = mk_i_udivrem(v1, UINT64_C(16), 0);
    v3 = (v2) % UINT64_C(4);
    v4 = v0.data[v3];
    v5 = mk_i_udivrem(v1, UINT64_C(16), 1);
    v6 = mk_i_narrow((uint64_t)(UINT64_C(4)) * (uint64_t)(v5), 64);
    v7 = mk_i_narrow((uint64_t)(v6), 32);
    v8 = mk_i_shr(v4, v7, 64, 0);
    v9 = mk_i_narrow((uint64_t)(v8) & (uint64_t)(UINT64_C(15)), 64);
    v10 = mk_i_narrow((uint64_t)(v9), 64);
    return v10;
}
__attribute__((noinline,used)) mk_s7 mk_fn113(mk_a16_mk_s7 *v0, uint64_t v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a4_uint64_t v2, v3, v4;
    MK_UNUSED_LOCAL mk_s7 v5, v13, v17;
    MK_UNUSED_LOCAL uint64_t v6, v7, v8, v10, v11, v12, v14, v15, v16;
    MK_UNUSED_LOCAL uint8_t v9;
    v2 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v3 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v4 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v5 = (mk_s7){ v2, v3, v4 };
    v6 = UINT64_C(0);
    v7 = UINT64_C(16);
    v8 = v6;
    for (;;) {
        v9 = ((uint64_t)(v8) < (uint64_t)(v7));
        if (!(v9)) break;
        v10 = v8;
        v11 = mk_i_narrow((uint64_t)(v8) + (uint64_t)(UINT64_C(1)), 64);
        v8 = v11;
        v12 = (v10) % UINT64_C(16);
        v13 = (*v0).data[v12];
        v14 = mk_i_narrow((uint64_t)(v10), 64);
        v15 = mk_i_narrow((uint64_t)(v1), 64);
        v16 = mk_fn87(v14, v15);
        v17 = mk_fn110(v13, v5, v16);
        v5 = v17;
    }
    return v5;
}
static mk_s7 mk_fn114(mk_a4_uint64_t v0, mk_a16_mk_s7 *v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a4_uint64_t v2, v3, v4;
    MK_UNUSED_LOCAL mk_s7 v5, v13, v14, v15, v16, v19, v20;
    MK_UNUSED_LOCAL uint64_t v6, v7, v8, v10, v11, v12, v17, v18;
    MK_UNUSED_LOCAL uint8_t v9;
    v2 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v3 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v4 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v5 = (mk_s7){ v2, v3, v4 };
    v6 = UINT64_C(0);
    v7 = UINT64_C(64);
    v8 = v6;
    for (;;) {
        v9 = ((uint64_t)(v8) < (uint64_t)(v7));
        if (!(v9)) break;
        v10 = v8;
        v11 = mk_i_narrow((uint64_t)(v8) + (uint64_t)(UINT64_C(1)), 64);
        v8 = v11;
        v12 = mk_i_narrow((uint64_t)(UINT64_C(63)) - (uint64_t)(v10), 64);
        v13 = mk_fn109(v5);
        v5 = v13;
        v14 = mk_fn109(v5);
        v5 = v14;
        v15 = mk_fn109(v5);
        v5 = v15;
        v16 = mk_fn109(v5);
        v5 = v16;
        v17 = mk_fn112(v0, v12);
        v18 = v17;
        v19 = mk_fn113(&((*v1)), v18);
        v20 = mk_fn108(v5, v19);
        v5 = v20;
    }
    return v5;
}
static mk_s7 mk_fn115(mk_a4_uint64_t v0, mk_a4_uint64_t v1, mk_s7 v2) {
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_a16_mk_s7 v3, v4, v88;
    MK_UNUSED_LOCAL mk_a4_uint64_t v5, v6, v7, v24, v25, v26, v28, v29, v30, v32, v33, v34, v36, v37, v38, v40;
    MK_UNUSED_LOCAL mk_a4_uint64_t v41, v42, v44, v45, v46, v48, v49, v50, v52, v53, v54, v56, v57, v58, v60, v61;
    MK_UNUSED_LOCAL mk_a4_uint64_t v62, v64, v65, v66, v68, v69, v70, v72, v73, v74, v76, v77, v78, v80, v81, v82;
    MK_UNUSED_LOCAL mk_a4_uint64_t v84, v85, v86;
    MK_UNUSED_LOCAL mk_s7 v8, v17, v18, v19, v20, v27, v31, v35, v39, v43, v47, v51, v55, v59, v63, v67;
    MK_UNUSED_LOCAL mk_s7 v71, v75, v79, v83, v87, v90, v91, v96, v97;
    MK_UNUSED_LOCAL uint64_t v9, v10, v11, v13, v14, v15, v21, v22, v89, v92, v93, v95;
    MK_UNUSED_LOCAL uint8_t v12, v16, v23, v94;
    v3 = mk_fn111(v2);
    v4 = v3;
    v5 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v6 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v7 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v8 = (mk_s7){ v5, v6, v7 };
    v9 = UINT64_C(0);
    v10 = UINT64_C(64);
    v11 = v9;
    for (;;) {
        v12 = ((uint64_t)(v11) < (uint64_t)(v10));
        if (!(v12)) break;
        v13 = v11;
        v14 = mk_i_narrow((uint64_t)(v11) + (uint64_t)(UINT64_C(1)), 64);
        v11 = v14;
        v15 = mk_i_narrow((uint64_t)(UINT64_C(63)) - (uint64_t)(v13), 64);
        v16 = ((uint64_t)(v13) > (uint64_t)(UINT64_C(0)));
        if (v16) {
            v17 = mk_fn109(v8);
            v8 = v17;
            v18 = mk_fn109(v8);
            v8 = v18;
            v19 = mk_fn109(v8);
            v8 = v19;
            v20 = mk_fn109(v8);
            v8 = v20;
        }
        v21 = mk_fn112(v0, v15);
        v22 = v21;
        v23 = !(((v22) == (UINT64_C(0))));
        if (v23) {
            v24 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
            v25 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
            v26 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
            v27 = (mk_s7){ v24, v25, v26 };
            v28 = (mk_a4_uint64_t){ .data = { UINT64_C(8784043285714375740), UINT64_C(8483257759279461889), UINT64_C(8789745728267363600), UINT64_C(1770019616739251654) } };
            v29 = (mk_a4_uint64_t){ .data = { UINT64_C(15992936863339206154), UINT64_C(10037038012062884956), UINT64_C(15197544864945402661), UINT64_C(9615747158586711429) } };
            v30 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
            v31 = (mk_s7){ v28, v29, v30 };
            v32 = (mk_a4_uint64_t){ .data = { UINT64_C(9583737883674400333), UINT64_C(12279877754802111101), UINT64_C(8296198976379850969), UINT64_C(17778859909846088251) } };
            v33 = (mk_a4_uint64_t){ .data = { UINT64_C(3401986641240187301), UINT64_C(1525831644595056632), UINT64_C(1849003687033449918), UINT64_C(8702493044913179195) } };
            v34 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
            v35 = (mk_s7){ v32, v33, v34 };
            v36 = (mk_a4_uint64_t){ .data = { UINT64_C(18423170064697770279), UINT64_C(12693387071620743675), UINT64_C(7398701556189346968), UINT64_C(2779682216903406718) } };
            v37 = (mk_a4_uint64_t){ .data = { UINT64_C(12703629940499916779), UINT64_C(6358598532389273114), UINT64_C(8683512038509439374), UINT64_C(15415938252666293255) } };
            v38 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
            v39 = (mk_s7){ v36, v37, v38 };
            v40 = (mk_a4_uint64_t){ .data = { UINT64_C(8408419572923862476), UINT64_C(5066733120953500019), UINT64_C(926242532005776114), UINT64_C(6301489109130024811) } };
            v41 = (mk_a4_uint64_t){ .data = { UINT64_C(3285079390283344806), UINT64_C(1685054835664548935), UINT64_C(7740622190510199342), UINT64_C(9561507292862134371) } };
            v42 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
            v43 = (mk_s7){ v40, v41, v42 };
            v44 = (mk_a4_uint64_t){ .data = { UINT64_C(13698695174800826869), UINT64_C(10442832251048252285), UINT64_C(10672604962207744524), UINT64_C(14485711676978308040) } };
            v45 = (mk_a4_uint64_t){ .data = { UINT64_C(16947216143812808464), UINT64_C(8342189264337602603), UINT64_C(3837253281927274344), UINT64_C(8331789856935110934) } };
            v46 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
            v47 = (mk_s7){ v44, v45, v46 };
            v48 = (mk_a4_uint64_t){ .data = { UINT64_C(4627808394696681034), UINT64_C(6174000022702321214), UINT64_C(15351247319787348909), UINT64_C(1371147458593240691) } };
            v49 = (mk_a4_uint64_t){ .data = { UINT64_C(10651965436787680331), UINT64_C(2998319090323362997), UINT64_C(17592419471314886417), UINT64_C(11874181791118522207) } };
            v50 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
            v51 = (mk_s7){ v48, v49, v50 };
            v52 = (mk_a4_uint64_t){ .data = { UINT64_C(524165018444839759), UINT64_C(3157588572894920951), UINT64_C(17599692088379947784), UINT64_C(1421537803477597699) } };
            v53 = (mk_a4_uint64_t){ .data = { UINT64_C(2902517390503550285), UINT64_C(7440776657136679901), UINT64_C(17263207614729765269), UINT64_C(16928425260420958311) } };
            v54 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
            v55 = (mk_s7){ v52, v53, v54 };
            v56 = (mk_a4_uint64_t){ .data = { UINT64_C(2878166099891431311), UINT64_C(5056053391262430293), UINT64_C(10345032411278802027), UINT64_C(13214556496570163981) } };
            v57 = (mk_a4_uint64_t){ .data = { UINT64_C(17698482058276194679), UINT64_C(2441850938900527637), UINT64_C(1314061001345252336), UINT64_C(6263402014353842038) } };
            v58 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
            v59 = (mk_s7){ v56, v57, v58 };
            v60 = (mk_a4_uint64_t){ .data = { UINT64_C(8487436533858443496), UINT64_C(12386798851261442113), UINT64_C(3224748875345095424), UINT64_C(16166568617729909099) } };
            v61 = (mk_a4_uint64_t){ .data = { UINT64_C(2213369110503306004), UINT64_C(6246347469485852131), UINT64_C(3129440554298978074), UINT64_C(605269941184323483) } };
            v62 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
            v63 = (mk_s7){ v60, v61, v62 };
            v64 = (mk_a4_uint64_t){ .data = { UINT64_C(3177531230451277512), UINT64_C(11022989490494865721), UINT64_C(8321856985295555401), UINT64_C(14727273563873821327) } };
            v65 = (mk_a4_uint64_t){ .data = { UINT64_C(876865438755954294), UINT64_C(14139765236890058248), UINT64_C(6880705719513638354), UINT64_C(8678887646434118325) } };
            v66 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
            v67 = (mk_s7){ v64, v65, v66 };
            v68 = (mk_a4_uint64_t){ .data = { UINT64_C(16896703203004244996), UINT64_C(11377226897030111200), UINT64_C(2302364246994590389), UINT64_C(4499255394192625779) } };
            v69 = (mk_a4_uint64_t){ .data = { UINT64_C(1906858144627445384), UINT64_C(2670515414718439880), UINT64_C(868537809054295101), UINT64_C(7535366755622172814) } };
            v70 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
            v71 = (mk_s7){ v68, v69, v70 };
            v72 = (mk_a4_uint64_t){ .data = { UINT64_C(339769604981749608), UINT64_C(12384581172556225075), UINT64_C(2596838235904096350), UINT64_C(5684069910326796630) } };
            v73 = (mk_a4_uint64_t){ .data = { UINT64_C(913125548148611907), UINT64_C(1661497269948077623), UINT64_C(2892028918424825190), UINT64_C(9220412792897768138) } };
            v74 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
            v75 = (mk_s7){ v72, v73, v74 };
            v76 = (mk_a4_uint64_t){ .data = { UINT64_C(14754959387565938441), UINT64_C(1023838193204581133), UINT64_C(13599978343236540433), UINT64_C(8323909593307920217) } };
            v77 = (mk_a4_uint64_t){ .data = { UINT64_C(3852032956982813055), UINT64_C(7526785533690696419), UINT64_C(8993798556223495105), UINT64_C(18140648187477079959) } };
            v78 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
            v79 = (mk_s7){ v76, v77, v78 };
            v80 = (mk_a4_uint64_t){ .data = { UINT64_C(11692087196810962506), UINT64_C(1328079167955601379), UINT64_C(1664008958165329504), UINT64_C(18063501818261063470) } };
            v81 = (mk_a4_uint64_t){ .data = { UINT64_C(2861243404839114859), UINT64_C(13702578580056324034), UINT64_C(16781565866279299035), UINT64_C(1524194541633674171) } };
            v82 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
            v83 = (mk_s7){ v80, v81, v82 };
            v84 = (mk_a4_uint64_t){ .data = { UINT64_C(8267721299596412251), UINT64_C(273633183929630283), UINT64_C(17164190306640434032), UINT64_C(16332882679719778825) } };
            v85 = (mk_a4_uint64_t){ .data = { UINT64_C(4663567915067622493), UINT64_C(15521151801790569253), UINT64_C(7273215397645141911), UINT64_C(2324445691280731636) } };
            v86 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
            v87 = (mk_s7){ v84, v85, v86 };
            v88 = (mk_a16_mk_s7){ .data = { v27, v31, v35, v39, v43, v47, v51, v55, v59, v63, v67, v71, v75, v79, v83, v87 } };
            v89 = (v22) % UINT64_C(16);
            v90 = v88.data[v89];
            v91 = mk_fn108(v8, v90);
            v8 = v91;
        }
        v92 = mk_fn112(v1, v15);
        v93 = v92;
        v94 = !(((v93) == (UINT64_C(0))));
        if (v94) {
            v95 = (v93) % UINT64_C(16);
            v96 = v4.data[v95];
            v97 = mk_fn108(v8, v96);
            v8 = v97;
        }
    }
    return v8;
}
static mk_s9 mk_fn116(mk_s7 v0) {
    (void)&v0;
    MK_UNUSED_LOCAL mk_a4_uint64_t v1, v2, v3, v4, v5, v6, v7, v8, v9;
    MK_UNUSED_LOCAL mk_s9 v10;
    v1 = v0.f2;
    v2 = mk_fn100(v1);
    v3 = v2;
    v4 = v0.f0;
    v5 = mk_fn92(v4, v3);
    v6 = mk_fn98(v5);
    v7 = v0.f1;
    v8 = mk_fn92(v7, v3);
    v9 = mk_fn98(v8);
    v10 = (mk_s9){ v6, v9 };
    return v10;
}
static uint8_t mk_fn117(mk_slice_uint8_t *v0, mk_s7 *restrict v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a4_uint64_t v7, v8, v9, v10, v11, v15, v18, v19, v20, v21, v22, v23, v25, v34, v35, v36;
    MK_UNUSED_LOCAL mk_a4_uint64_t v39, v40, v41, v42, v43, v44, v45, v46, v48, v52, v56, v57, v58;
    MK_UNUSED_LOCAL mk_s7 v26, v59;
    MK_UNUSED_LOCAL uint64_t v2, v4, v27, v29, v49, v50, v51, v54;
    MK_UNUSED_LOCAL uint8_t v3, v5, v6, v12, v13, v14, v16, v17, v24, v28, v30, v31, v32, v33, v37, v38;
    MK_UNUSED_LOCAL uint8_t v47, v53, v55;
    v2 = ((*v0)).len;
    v3 = ((v2) == (UINT64_C(65)));
    if (v3) {
        v4 = ((UINT64_C(0)) < ((*v0)).len ? (UINT64_C(0)) : (UINT64_C(0)) % (((*v0)).len + (((*v0)).len == 0)));
        v5 = (*v0).data[v4];
        v6 = !(((v5) == (UINT64_C(4))));
        if (v6) {
            return 0;
        }
        v7 = mk_fn105(&((*v0)), UINT64_C(1));
        v8 = v7;
        v9 = mk_fn105(&((*v0)), UINT64_C(33));
        v10 = v9;
        v11 = (mk_a4_uint64_t){ .data = { UINT64_C(18446744073709551615), UINT64_C(4294967295), UINT64_C(0), UINT64_C(18446744069414584321) } };
        v12 = mk_fn88(v8, v11);
        v13 = !(v12);
        if (v13) {
            v14 = 1;
        }
        else {
            v15 = (mk_a4_uint64_t){ .data = { UINT64_C(18446744073709551615), UINT64_C(4294967295), UINT64_C(0), UINT64_C(18446744069414584321) } };
            v16 = mk_fn88(v10, v15);
            v17 = !(v16);
            v14 = v17;
        }
        if (v14) {
            return 0;
        }
        v18 = mk_fn97(v8);
        v19 = v18;
        v20 = mk_fn97(v10);
        v21 = v20;
        v22 = mk_fn96(v21);
        v23 = mk_fn101(v19);
        v24 = !(eq_mk_a4_uint64_t(&(v22), &(v23)));
        if (v24) {
            return 0;
        }
        v25 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
        v26 = (mk_s7){ v19, v21, v25 };
        (*v1) = v26;
        return 1;
    }
    v27 = ((*v0)).len;
    v28 = ((v27) == (UINT64_C(33)));
    if (v28) {
        v29 = ((UINT64_C(0)) < ((*v0)).len ? (UINT64_C(0)) : (UINT64_C(0)) % (((*v0)).len + (((*v0)).len == 0)));
        v30 = (*v0).data[v29];
        v31 = !(((v30) == (UINT64_C(2))));
        if (v31) {
            v33 = !(((v30) == (UINT64_C(3))));
            v32 = v33;
        }
        else {
            v32 = 0;
        }
        if (v32) {
            return 0;
        }
        v34 = mk_fn105(&((*v0)), UINT64_C(1));
        v35 = v34;
        v36 = (mk_a4_uint64_t){ .data = { UINT64_C(18446744073709551615), UINT64_C(4294967295), UINT64_C(0), UINT64_C(18446744069414584321) } };
        v37 = mk_fn88(v35, v36);
        v38 = !(v37);
        if (v38) {
            return 0;
        }
        v39 = mk_fn97(v35);
        v40 = v39;
        v41 = mk_fn101(v40);
        v42 = v41;
        v43 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(1073741824), UINT64_C(4611686018427387904), UINT64_C(4611686017353646080) } };
        v44 = mk_fn99(v42, v43);
        v45 = v44;
        v46 = mk_fn96(v45);
        v47 = !(eq_mk_a4_uint64_t(&(v46), &(v42)));
        if (v47) {
            return 0;
        }
        v48 = mk_fn98(v45);
        v49 = (UINT64_C(0)) % UINT64_C(4);
        v50 = v48.data[v49];
        v51 = mk_i_narrow((uint64_t)(v50) & (uint64_t)(UINT64_C(1)), 64);
        v52 = v45;
        v53 = mk_i_narrow((uint64_t)(v30) & (uint64_t)(UINT64_C(1)), 8);
        v54 = mk_i_narrow((uint64_t)(v53), 64);
        v55 = !(((v51) == (v54)));
        if (v55) {
            v56 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
            v57 = mk_fn95(v56, v45);
            v52 = v57;
        }
        v58 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
        v59 = (mk_s7){ v40, v52, v58 };
        (*v1) = v59;
        return 1;
    }
    return 0;
}
static mk_a65_uint8_t mk_fn118(mk_a4_uint64_t v0, mk_a4_uint64_t v1) {
    (void)&v0;
    (void)&v1;
    mk_a65_uint8_t v2;
    (void)&v2;
    uint64_t v3;
    (void)&v3;
    for (size_t i = 0; i < 65; ++i) {
        v2.data[i] = UINT64_C(0);
    }
    (void)mk_fn106(v0, &(mk_slice_uint8_t){ .data = v2.data, .len = UINT64_C(65) }, UINT64_C(1));
    (void)mk_fn106(v1, &(mk_slice_uint8_t){ .data = v2.data, .len = UINT64_C(65) }, UINT64_C(33));
    v3 = (UINT64_C(0)) % UINT64_C(65);
    v2.data[v3] = UINT64_C(4);
    return v2;
}
static mk_a33_uint8_t mk_fn119(mk_a4_uint64_t v0, mk_a4_uint64_t v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a33_uint8_t v8;
    MK_UNUSED_LOCAL uint64_t v2, v3, v4, v9;
    MK_UNUSED_LOCAL uint8_t v5, v6, v7;
    v2 = (UINT64_C(0)) % UINT64_C(4);
    v3 = v1.data[v2];
    v4 = mk_i_narrow((uint64_t)(v3) & (uint64_t)(UINT64_C(1)), 64);
    v5 = ((v4) == (UINT64_C(1)));
    if (v5) {
        v6 = UINT64_C(3);
    }
    else {
        v6 = UINT64_C(2);
    }
    v7 = v6;
    for (size_t i = 0; i < 33; ++i) {
        v8.data[i] = UINT64_C(0);
    }
    (void)mk_fn106(v0, &(mk_slice_uint8_t){ .data = v8.data, .len = UINT64_C(33) }, UINT64_C(1));
    v9 = (UINT64_C(0)) % UINT64_C(33);
    v8.data[v9] = v7;
    return v8;
}
static uint8_t mk_fn120(mk_a32_uint8_t *v0, mk_a4_uint64_t *restrict v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a4_uint64_t v4, v5, v6;
    MK_UNUSED_LOCAL uint8_t v2, v3, v7, v8, v9, v10;
    v2 = mk_fn107(&((*v0)));
    v3 = v2;
    v4 = mk_fn105(&(mk_slice_uint8_t){ .data = (*v0).data, .len = UINT64_C(32) }, UINT64_C(0));
    v5 = v4;
    v6 = (mk_a4_uint64_t){ .data = { UINT64_C(17562291160714782033), UINT64_C(13611842547513532036), UINT64_C(18446744073709551615), UINT64_C(18446744069414584320) } };
    v7 = mk_fn88(v5, v6);
    v8 = v7;
    if (v3) {
        v9 = 1;
    }
    else {
        v10 = !(v8);
        v9 = v10;
    }
    if (v9) {
        return 0;
    }
    (*v1) = v5;
    return 1;
}
static uint8_t mk_fn121(mk_slice_uint8_t *v0, mk_a32_uint8_t *v1, mk_a32_uint8_t *v2, mk_a32_uint8_t *v3, uint8_t v4) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    (void)&v3;
    (void)&v4;
    MK_UNUSED_LOCAL mk_a4_uint64_t v11, v12, v13, v18, v19, v20, v21, v22, v26, v30, v32, v33, v34, v35, v36, v37;
    MK_UNUSED_LOCAL mk_a4_uint64_t v38, v39, v40, v41, v44, v46, v47, v48, v49, v51, v53, v54, v55, v56, v57, v58;
    MK_UNUSED_LOCAL mk_a4_uint64_t v59;
    MK_UNUSED_LOCAL mk_s7 v14, v42, v43;
    MK_UNUSED_LOCAL uint64_t v8;
    MK_UNUSED_LOCAL uint8_t v5, v6, v7, v9, v10, v15, v16, v17, v23, v24, v25, v27, v28, v29, v31, v45;
    MK_UNUSED_LOCAL uint8_t v50, v52, v60;
    v5 = mk_fn107(&((*v2)));
    if (v5) {
        return 0;
    }
    v6 = mk_fn107(&((*v3)));
    if (v6) {
        return 0;
    }
    if (v4) {
        v8 = (UINT64_C(0)) % UINT64_C(32);
        v9 = (*v3).data[v8];
        v10 = ((uint64_t)(v9) > (uint64_t)(UINT64_C(127)));
        v7 = v10;
    }
    else {
        v7 = 0;
    }
    if (v7) {
        return 0;
    }
    v11 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v12 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v13 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v14 = (mk_s7){ v11, v12, v13 };
    v15 = mk_fn117(&((*v0)), &(v14));
    v16 = v15;
    v17 = !(v16);
    if (v17) {
        return 0;
    }
    v18 = mk_fn105(&(mk_slice_uint8_t){ .data = (*v2).data, .len = UINT64_C(32) }, UINT64_C(0));
    v19 = v18;
    v20 = mk_fn105(&(mk_slice_uint8_t){ .data = (*v3).data, .len = UINT64_C(32) }, UINT64_C(0));
    v21 = v20;
    v22 = (mk_a4_uint64_t){ .data = { UINT64_C(17562291160714782033), UINT64_C(13611842547513532036), UINT64_C(18446744073709551615), UINT64_C(18446744069414584320) } };
    v23 = mk_fn88(v19, v22);
    v24 = !(v23);
    if (v24) {
        v25 = 1;
    }
    else {
        v26 = (mk_a4_uint64_t){ .data = { UINT64_C(17562291160714782033), UINT64_C(13611842547513532036), UINT64_C(18446744073709551615), UINT64_C(18446744069414584320) } };
        v27 = mk_fn88(v21, v26);
        v28 = !(v27);
        v25 = v28;
    }
    if (v25) {
        return 0;
    }
    if (v4) {
        v30 = (mk_a4_uint64_t){ .data = { UINT64_C(8781145580357391016), UINT64_C(16029293310611541826), UINT64_C(9223372036854775807), UINT64_C(9223372034707292160) } };
        v31 = mk_fn88(v30, v21);
        v29 = v31;
    }
    else {
        v29 = 0;
    }
    if (v29) {
        return 0;
    }
    v32 = mk_fn105(&(mk_slice_uint8_t){ .data = (*v1).data, .len = UINT64_C(32) }, UINT64_C(0));
    v33 = (mk_a4_uint64_t){ .data = { UINT64_C(17562291160714782033), UINT64_C(13611842547513532036), UINT64_C(18446744073709551615), UINT64_C(18446744069414584320) } };
    v34 = mk_fn90(v32, v33);
    v35 = v34;
    v36 = mk_fn104(v21);
    v37 = v36;
    v38 = mk_fn93(v37, v35);
    v39 = v38;
    v40 = mk_fn93(v37, v19);
    v41 = v40;
    v42 = mk_fn115(v39, v41, v14);
    v43 = v42;
    v44 = v43.f2;
    v45 = mk_fn89(v44);
    if (v45) {
        return 0;
    }
    v46 = mk_fn97(v19);
    v47 = v43.f2;
    v48 = mk_fn92(v46, v47);
    v49 = v43.f0;
    v50 = eq_mk_a4_uint64_t(&(v48), &(v49));
    if (v50) {
        return 1;
    }
    v51 = (mk_a4_uint64_t){ .data = { UINT64_C(884452912994769582), UINT64_C(4834901530490986875), UINT64_C(0), UINT64_C(0) } };
    v52 = mk_fn88(v19, v51);
    if (v52) {
        v53 = (mk_a4_uint64_t){ .data = { UINT64_C(17562291160714782033), UINT64_C(13611842547513532036), UINT64_C(18446744073709551615), UINT64_C(18446744069414584320) } };
        v54 = mk_fn94(v19, v53);
        v55 = v54;
        v56 = mk_fn97(v55);
        v57 = v43.f2;
        v58 = mk_fn92(v56, v57);
        v59 = v43.f0;
        v60 = eq_mk_a4_uint64_t(&(v58), &(v59));
        return v60;
    }
    return 0;
}
static mk_a32_uint8_t mk_fn122(mk_slice_uint8_t *v0, uint64_t v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a32_uint8_t v2;
    MK_UNUSED_LOCAL uint64_t v3, v4, v5, v7, v8, v9, v10, v11;
    MK_UNUSED_LOCAL uint8_t v6, v12;
    for (size_t i = 0; i < 32; ++i) {
        v2.data[i] = UINT64_C(0);
    }
    v3 = UINT64_C(0);
    v4 = UINT64_C(32);
    v5 = v3;
    for (;;) {
        v6 = ((uint64_t)(v5) < (uint64_t)(v4));
        if (!(v6)) break;
        v7 = v5;
        v8 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);
        v5 = v8;
        v9 = (v7) % UINT64_C(32);
        v10 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(v7), 64);
        v11 = ((v10) < ((*v0)).len ? (v10) : (v10) % (((*v0)).len + (((*v0)).len == 0)));
        v12 = (*v0).data[v11];
        v2.data[v9] = v12;
    }
    return v2;
}
static uint64_t mk_fn123(mk_slice_uint8_t *v0, uint64_t v1, mk_a64_uint8_t *restrict v2, uint64_t v3) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    (void)&v3;
    MK_UNUSED_LOCAL uint64_t v4, v7, v8, v10, v13, v14, v16, v21, v22, v23, v25, v26, v33, v34, v41, v42;
    MK_UNUSED_LOCAL uint64_t v43, v44, v45, v46, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v59, v60;
    MK_UNUSED_LOCAL uint8_t v5, v6, v9, v11, v12, v15, v17, v18, v19, v20, v24, v27, v28, v29, v30, v31;
    MK_UNUSED_LOCAL uint8_t v32, v35, v36, v37, v38, v39, v40, v47, v58;
    v4 = ((*v0)).len;
    v5 = ((uint64_t)(v1) >= (uint64_t)(v4));
    if (v5) {
        v6 = 1;
    }
    else {
        v7 = ((*v0)).len;
        v8 = mk_i_narrow((uint64_t)(v7) - (uint64_t)(v1), 64);
        v9 = ((uint64_t)(v8) < (uint64_t)(UINT64_C(3)));
        v6 = v9;
    }
    if (v6) {
        return UINT64_C(0);
    }
    v10 = ((v1) < ((*v0)).len ? (v1) : (v1) % (((*v0)).len + (((*v0)).len == 0)));
    v11 = (*v0).data[v10];
    v12 = !(((v11) == (UINT64_C(2))));
    if (v12) {
        return UINT64_C(0);
    }
    v13 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(UINT64_C(1)), 64);
    v14 = ((v13) < ((*v0)).len ? (v13) : (v13) % (((*v0)).len + (((*v0)).len == 0)));
    v15 = (*v0).data[v14];
    v16 = mk_i_narrow((uint64_t)(v15), 64);
    v17 = ((v16) == (UINT64_C(0)));
    if (v17) {
        v18 = 1;
    }
    else {
        v19 = ((uint64_t)(v16) > (uint64_t)(UINT64_C(33)));
        v18 = v19;
    }
    if (v18) {
        v20 = 1;
    }
    else {
        v21 = ((*v0)).len;
        v22 = mk_i_narrow((uint64_t)(v21) - (uint64_t)(v1), 64);
        v23 = mk_i_narrow((uint64_t)(v22) - (uint64_t)(UINT64_C(2)), 64);
        v24 = ((uint64_t)(v16) > (uint64_t)(v23));
        v20 = v24;
    }
    if (v20) {
        return UINT64_C(0);
    }
    v25 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(UINT64_C(2)), 64);
    v26 = ((v25) < ((*v0)).len ? (v25) : (v25) % (((*v0)).len + (((*v0)).len == 0)));
    v27 = (*v0).data[v26];
    v28 = ((uint64_t)(v27) >= (uint64_t)(UINT64_C(128)));
    if (v28) {
        return UINT64_C(0);
    }
    v29 = ((uint64_t)(v16) > (uint64_t)(UINT64_C(1)));
    if (v29) {
        v31 = ((v27) == (UINT64_C(0)));
        v30 = v31;
    }
    else {
        v30 = 0;
    }
    if (v30) {
        v33 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(UINT64_C(3)), 64);
        v34 = ((v33) < ((*v0)).len ? (v33) : (v33) % (((*v0)).len + (((*v0)).len == 0)));
        v35 = (*v0).data[v34];
        v36 = ((uint64_t)(v35) < (uint64_t)(UINT64_C(128)));
        v32 = v36;
    }
    else {
        v32 = 0;
    }
    if (v32) {
        return UINT64_C(0);
    }
    v37 = ((v16) == (UINT64_C(33)));
    if (v37) {
        v39 = !(((v27) == (UINT64_C(0))));
        v38 = v39;
    }
    else {
        v38 = 0;
    }
    if (v38) {
        return UINT64_C(0);
    }
    v40 = ((v16) == (UINT64_C(33)));
    if (v40) {
        v41 = UINT64_C(1);
    }
    else {
        v41 = UINT64_C(0);
    }
    v42 = v41;
    v43 = mk_i_narrow((uint64_t)(v16) - (uint64_t)(v42), 64);
    v44 = UINT64_C(0);
    v45 = v43;
    v46 = v44;
    for (;;) {
        v47 = ((uint64_t)(v46) < (uint64_t)(v45));
        if (!(v47)) break;
        v48 = v46;
        v49 = mk_i_narrow((uint64_t)(v46) + (uint64_t)(UINT64_C(1)), 64);
        v46 = v49;
        v50 = mk_i_narrow((uint64_t)(v3) + (uint64_t)(UINT64_C(32)), 64);
        v51 = mk_i_narrow((uint64_t)(v50) - (uint64_t)(v43), 64);
        v52 = mk_i_narrow((uint64_t)(v51) + (uint64_t)(v48), 64);
        v53 = (v52) % UINT64_C(64);
        v54 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(UINT64_C(2)), 64);
        v55 = mk_i_narrow((uint64_t)(v54) + (uint64_t)(v42), 64);
        v56 = mk_i_narrow((uint64_t)(v55) + (uint64_t)(v48), 64);
        v57 = ((v56) < ((*v0)).len ? (v56) : (v56) % (((*v0)).len + (((*v0)).len == 0)));
        v58 = (*v0).data[v57];
        (*v2).data[v53] = v58;
    }
    v59 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(UINT64_C(2)), 64);
    v60 = mk_i_narrow((uint64_t)(v59) + (uint64_t)(v16), 64);
    return v60;
}
static uint64_t mk_fn124(mk_a64_uint8_t *v0, uint64_t v1, mk_a72_uint8_t *restrict v2, uint64_t v3) {
    (void)&v0;
    (void)&v1;
    (void)&v2;
    (void)&v3;
    MK_UNUSED_LOCAL uint64_t v4, v5, v6, v7, v9, v10, v11, v12, v15, v16, v17, v20, v21, v22, v23, v24;
    MK_UNUSED_LOCAL uint64_t v25, v28, v29, v30, v31, v32, v34, v35, v36, v37, v38, v39, v40, v41, v42, v44;
    MK_UNUSED_LOCAL uint64_t v45, v46;
    MK_UNUSED_LOCAL uint8_t v8, v13, v14, v18, v19, v26, v27, v33, v43;
    v4 = UINT64_C(31);
    v5 = UINT64_C(0);
    v6 = UINT64_C(31);
    v7 = v5;
    for (;;) {
        v8 = ((uint64_t)(v7) < (uint64_t)(v6));
        if (!(v8)) break;
        v9 = v7;
        v10 = mk_i_narrow((uint64_t)(v7) + (uint64_t)(UINT64_C(1)), 64);
        v7 = v10;
        v11 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(v9), 64);
        v12 = (v11) % UINT64_C(64);
        v13 = (*v0).data[v12];
        v14 = !(((v13) == (UINT64_C(0))));
        if (v14) {
            v4 = v9;
            goto mk_break_s4;
        }
    }
    mk_break_s4: ;
    v15 = mk_i_narrow((uint64_t)(UINT64_C(32)) - (uint64_t)(v4), 64);
    v16 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(v4), 64);
    v17 = (v16) % UINT64_C(64);
    v18 = (*v0).data[v17];
    v19 = ((uint64_t)(v18) >= (uint64_t)(UINT64_C(128)));
    if (v19) {
        v20 = UINT64_C(1);
    }
    else {
        v20 = UINT64_C(0);
    }
    v21 = v20;
    v22 = (v3) % UINT64_C(72);
    (*v2).data[v22] = UINT64_C(2);
    v23 = mk_i_narrow((uint64_t)(v3) + (uint64_t)(UINT64_C(1)), 64);
    v24 = (v23) % UINT64_C(72);
    v25 = mk_i_narrow((uint64_t)(v15) + (uint64_t)(v21), 64);
    v26 = mk_i_narrow((uint64_t)(v25), 8);
    (*v2).data[v24] = v26;
    v27 = ((v21) == (UINT64_C(1)));
    if (v27) {
        v28 = mk_i_narrow((uint64_t)(v3) + (uint64_t)(UINT64_C(2)), 64);
        v29 = (v28) % UINT64_C(72);
        (*v2).data[v29] = UINT64_C(0);
    }
    v30 = UINT64_C(0);
    v31 = v15;
    v32 = v30;
    for (;;) {
        v33 = ((uint64_t)(v32) < (uint64_t)(v31));
        if (!(v33)) break;
        v34 = v32;
        v35 = mk_i_narrow((uint64_t)(v32) + (uint64_t)(UINT64_C(1)), 64);
        v32 = v35;
        v36 = mk_i_narrow((uint64_t)(v3) + (uint64_t)(UINT64_C(2)), 64);
        v37 = mk_i_narrow((uint64_t)(v36) + (uint64_t)(v21), 64);
        v38 = mk_i_narrow((uint64_t)(v37) + (uint64_t)(v34), 64);
        v39 = (v38) % UINT64_C(72);
        v40 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(v4), 64);
        v41 = mk_i_narrow((uint64_t)(v40) + (uint64_t)(v34), 64);
        v42 = (v41) % UINT64_C(64);
        v43 = (*v0).data[v42];
        (*v2).data[v39] = v43;
    }
    v44 = mk_i_narrow((uint64_t)(v3) + (uint64_t)(UINT64_C(2)), 64);
    v45 = mk_i_narrow((uint64_t)(v44) + (uint64_t)(v21), 64);
    v46 = mk_i_narrow((uint64_t)(v45) + (uint64_t)(v15), 64);
    return v46;
}
static uint8_t mk_fn125(mk_a32_uint8_t *v0, mk_a32_uint8_t *v1, mk_a32_uint8_t *v2, mk_a64_uint8_t *restrict v3) {
    (void)&v0;
    (void)&v1;
    (void)&v2;
    (void)&v3;
    MK_UNUSED_LOCAL mk_a16_mk_s7 v76;
    MK_UNUSED_LOCAL mk_a4_uint64_t v4, v8, v12, v13, v14, v16, v17, v18, v20, v21, v22, v24, v25, v26, v28, v29;
    MK_UNUSED_LOCAL mk_a4_uint64_t v30, v32, v33, v34, v36, v37, v38, v40, v41, v42, v44, v45, v46, v48, v49, v50;
    MK_UNUSED_LOCAL mk_a4_uint64_t v52, v53, v54, v56, v57, v58, v60, v61, v62, v64, v65, v66, v68, v69, v70, v72;
    MK_UNUSED_LOCAL mk_a4_uint64_t v73, v74, v80, v81, v82, v83, v85, v86, v87, v88, v89, v90, v91, v92, v93, v94;
    MK_UNUSED_LOCAL mk_a4_uint64_t v95, v96, v97;
    MK_UNUSED_LOCAL mk_a64_uint8_t v99;
    MK_UNUSED_LOCAL mk_s7 v15, v19, v23, v27, v31, v35, v39, v43, v47, v51, v55, v59, v63, v67, v71, v75;
    MK_UNUSED_LOCAL mk_s7 v77, v78;
    MK_UNUSED_LOCAL mk_s9 v79;
    MK_UNUSED_LOCAL uint8_t v5, v6, v7, v9, v10, v11, v84, v98;
    v4 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v5 = mk_fn120(&((*v0)), &(v4));
    v6 = v5;
    v7 = !(v6);
    if (v7) {
        return 0;
    }
    v8 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v9 = mk_fn120(&((*v2)), &(v8));
    v10 = v9;
    v11 = !(v10);
    if (v11) {
        return 0;
    }
    v12 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v13 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v14 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v15 = (mk_s7){ v12, v13, v14 };
    v16 = (mk_a4_uint64_t){ .data = { UINT64_C(8784043285714375740), UINT64_C(8483257759279461889), UINT64_C(8789745728267363600), UINT64_C(1770019616739251654) } };
    v17 = (mk_a4_uint64_t){ .data = { UINT64_C(15992936863339206154), UINT64_C(10037038012062884956), UINT64_C(15197544864945402661), UINT64_C(9615747158586711429) } };
    v18 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v19 = (mk_s7){ v16, v17, v18 };
    v20 = (mk_a4_uint64_t){ .data = { UINT64_C(9583737883674400333), UINT64_C(12279877754802111101), UINT64_C(8296198976379850969), UINT64_C(17778859909846088251) } };
    v21 = (mk_a4_uint64_t){ .data = { UINT64_C(3401986641240187301), UINT64_C(1525831644595056632), UINT64_C(1849003687033449918), UINT64_C(8702493044913179195) } };
    v22 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v23 = (mk_s7){ v20, v21, v22 };
    v24 = (mk_a4_uint64_t){ .data = { UINT64_C(18423170064697770279), UINT64_C(12693387071620743675), UINT64_C(7398701556189346968), UINT64_C(2779682216903406718) } };
    v25 = (mk_a4_uint64_t){ .data = { UINT64_C(12703629940499916779), UINT64_C(6358598532389273114), UINT64_C(8683512038509439374), UINT64_C(15415938252666293255) } };
    v26 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v27 = (mk_s7){ v24, v25, v26 };
    v28 = (mk_a4_uint64_t){ .data = { UINT64_C(8408419572923862476), UINT64_C(5066733120953500019), UINT64_C(926242532005776114), UINT64_C(6301489109130024811) } };
    v29 = (mk_a4_uint64_t){ .data = { UINT64_C(3285079390283344806), UINT64_C(1685054835664548935), UINT64_C(7740622190510199342), UINT64_C(9561507292862134371) } };
    v30 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v31 = (mk_s7){ v28, v29, v30 };
    v32 = (mk_a4_uint64_t){ .data = { UINT64_C(13698695174800826869), UINT64_C(10442832251048252285), UINT64_C(10672604962207744524), UINT64_C(14485711676978308040) } };
    v33 = (mk_a4_uint64_t){ .data = { UINT64_C(16947216143812808464), UINT64_C(8342189264337602603), UINT64_C(3837253281927274344), UINT64_C(8331789856935110934) } };
    v34 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v35 = (mk_s7){ v32, v33, v34 };
    v36 = (mk_a4_uint64_t){ .data = { UINT64_C(4627808394696681034), UINT64_C(6174000022702321214), UINT64_C(15351247319787348909), UINT64_C(1371147458593240691) } };
    v37 = (mk_a4_uint64_t){ .data = { UINT64_C(10651965436787680331), UINT64_C(2998319090323362997), UINT64_C(17592419471314886417), UINT64_C(11874181791118522207) } };
    v38 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v39 = (mk_s7){ v36, v37, v38 };
    v40 = (mk_a4_uint64_t){ .data = { UINT64_C(524165018444839759), UINT64_C(3157588572894920951), UINT64_C(17599692088379947784), UINT64_C(1421537803477597699) } };
    v41 = (mk_a4_uint64_t){ .data = { UINT64_C(2902517390503550285), UINT64_C(7440776657136679901), UINT64_C(17263207614729765269), UINT64_C(16928425260420958311) } };
    v42 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v43 = (mk_s7){ v40, v41, v42 };
    v44 = (mk_a4_uint64_t){ .data = { UINT64_C(2878166099891431311), UINT64_C(5056053391262430293), UINT64_C(10345032411278802027), UINT64_C(13214556496570163981) } };
    v45 = (mk_a4_uint64_t){ .data = { UINT64_C(17698482058276194679), UINT64_C(2441850938900527637), UINT64_C(1314061001345252336), UINT64_C(6263402014353842038) } };
    v46 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v47 = (mk_s7){ v44, v45, v46 };
    v48 = (mk_a4_uint64_t){ .data = { UINT64_C(8487436533858443496), UINT64_C(12386798851261442113), UINT64_C(3224748875345095424), UINT64_C(16166568617729909099) } };
    v49 = (mk_a4_uint64_t){ .data = { UINT64_C(2213369110503306004), UINT64_C(6246347469485852131), UINT64_C(3129440554298978074), UINT64_C(605269941184323483) } };
    v50 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v51 = (mk_s7){ v48, v49, v50 };
    v52 = (mk_a4_uint64_t){ .data = { UINT64_C(3177531230451277512), UINT64_C(11022989490494865721), UINT64_C(8321856985295555401), UINT64_C(14727273563873821327) } };
    v53 = (mk_a4_uint64_t){ .data = { UINT64_C(876865438755954294), UINT64_C(14139765236890058248), UINT64_C(6880705719513638354), UINT64_C(8678887646434118325) } };
    v54 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v55 = (mk_s7){ v52, v53, v54 };
    v56 = (mk_a4_uint64_t){ .data = { UINT64_C(16896703203004244996), UINT64_C(11377226897030111200), UINT64_C(2302364246994590389), UINT64_C(4499255394192625779) } };
    v57 = (mk_a4_uint64_t){ .data = { UINT64_C(1906858144627445384), UINT64_C(2670515414718439880), UINT64_C(868537809054295101), UINT64_C(7535366755622172814) } };
    v58 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v59 = (mk_s7){ v56, v57, v58 };
    v60 = (mk_a4_uint64_t){ .data = { UINT64_C(339769604981749608), UINT64_C(12384581172556225075), UINT64_C(2596838235904096350), UINT64_C(5684069910326796630) } };
    v61 = (mk_a4_uint64_t){ .data = { UINT64_C(913125548148611907), UINT64_C(1661497269948077623), UINT64_C(2892028918424825190), UINT64_C(9220412792897768138) } };
    v62 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v63 = (mk_s7){ v60, v61, v62 };
    v64 = (mk_a4_uint64_t){ .data = { UINT64_C(14754959387565938441), UINT64_C(1023838193204581133), UINT64_C(13599978343236540433), UINT64_C(8323909593307920217) } };
    v65 = (mk_a4_uint64_t){ .data = { UINT64_C(3852032956982813055), UINT64_C(7526785533690696419), UINT64_C(8993798556223495105), UINT64_C(18140648187477079959) } };
    v66 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v67 = (mk_s7){ v64, v65, v66 };
    v68 = (mk_a4_uint64_t){ .data = { UINT64_C(11692087196810962506), UINT64_C(1328079167955601379), UINT64_C(1664008958165329504), UINT64_C(18063501818261063470) } };
    v69 = (mk_a4_uint64_t){ .data = { UINT64_C(2861243404839114859), UINT64_C(13702578580056324034), UINT64_C(16781565866279299035), UINT64_C(1524194541633674171) } };
    v70 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v71 = (mk_s7){ v68, v69, v70 };
    v72 = (mk_a4_uint64_t){ .data = { UINT64_C(8267721299596412251), UINT64_C(273633183929630283), UINT64_C(17164190306640434032), UINT64_C(16332882679719778825) } };
    v73 = (mk_a4_uint64_t){ .data = { UINT64_C(4663567915067622493), UINT64_C(15521151801790569253), UINT64_C(7273215397645141911), UINT64_C(2324445691280731636) } };
    v74 = (mk_a4_uint64_t){ .data = { UINT64_C(1), UINT64_C(18446744069414584320), UINT64_C(18446744073709551615), UINT64_C(4294967294) } };
    v75 = (mk_s7){ v72, v73, v74 };
    v76 = (mk_a16_mk_s7){ .data = { v15, v19, v23, v27, v31, v35, v39, v43, v47, v51, v55, v59, v63, v67, v71, v75 } };
    v77 = mk_fn114(v8, &(v76));
    v78 = v77;
    v79 = mk_fn116(v78);
    v80 = v79.f0;
    v81 = (mk_a4_uint64_t){ .data = { UINT64_C(17562291160714782033), UINT64_C(13611842547513532036), UINT64_C(18446744073709551615), UINT64_C(18446744069414584320) } };
    v82 = mk_fn90(v80, v81);
    v83 = v82;
    v84 = mk_fn89(v83);
    if (v84) {
        return 0;
    }
    v85 = mk_fn105(&(mk_slice_uint8_t){ .data = (*v1).data, .len = UINT64_C(32) }, UINT64_C(0));
    v86 = (mk_a4_uint64_t){ .data = { UINT64_C(17562291160714782033), UINT64_C(13611842547513532036), UINT64_C(18446744073709551615), UINT64_C(18446744069414584320) } };
    v87 = mk_fn90(v85, v86);
    v88 = v87;
    v89 = mk_fn104(v8);
    v90 = v89;
    v91 = mk_fn102(v4);
    v92 = mk_fn93(v91, v83);
    v93 = v92;
    v94 = (mk_a4_uint64_t){ .data = { UINT64_C(17562291160714782033), UINT64_C(13611842547513532036), UINT64_C(18446744073709551615), UINT64_C(18446744069414584320) } };
    v95 = mk_fn91(v88, v93, v94);
    v96 = mk_fn93(v90, v95);
    v97 = v96;
    v98 = mk_fn89(v97);
    if (v98) {
        return 0;
    }
    for (size_t i = 0; i < 64; ++i) {
        v99.data[i] = UINT64_C(0);
    }
    (void)mk_fn106(v83, &(mk_slice_uint8_t){ .data = v99.data, .len = UINT64_C(64) }, UINT64_C(0));
    (void)mk_fn106(v97, &(mk_slice_uint8_t){ .data = v99.data, .len = UINT64_C(64) }, UINT64_C(32));
    (*v3) = v99;
    return 1;
}
static mk_a32_uint8_t mk_fn126(mk_a32_uint8_t *v0, mk_slice_uint8_t *v1, uint64_t v2) {
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    uint64_t v3;
    (void)&v3;
    uint64_t v4;
    (void)&v4;
    mk_a32_uint8_t v5;
    (void)&v5;
    v4 = (v2) <= ((*v1)).len ? (v2) : ((*v1)).len;
    v3 = (UINT64_C(0)) <= v4 ? (UINT64_C(0)) : v4;
    v5 = mk_fn9(&(mk_slice_uint8_t){ .data = (*v0).data, .len = UINT64_C(32) }, &(((mk_slice_uint8_t){ .data = (((*v1)).data) + (v3), .len = (v4) - (v3) })));
    return v5;
}
static uint8_t mk_fn127(mk_a32_uint8_t *v0, mk_a32_uint8_t *v1, mk_a32_uint8_t *restrict v2) {
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_a32_uint8_t v23, v24, v26, v27, v38, v39, v47, v61, v62;
    MK_UNUSED_LOCAL mk_a33_uint8_t v40;
    MK_UNUSED_LOCAL mk_a4_uint64_t v3, v7, v8, v9, v10, v48;
    MK_UNUSED_LOCAL mk_a97_uint8_t v11;
    MK_UNUSED_LOCAL uint64_t v12, v13, v14, v16, v17, v18, v19, v20, v21, v25, v28, v29, v30, v32, v33, v34;
    MK_UNUSED_LOCAL uint64_t v35, v37, v41, v42, v43, v45, v46, v51, v52, v53, v55, v56, v57, v58, v60;
    MK_UNUSED_LOCAL uint8_t v4, v5, v6, v15, v22, v31, v36, v44, v49, v50, v54, v59;
    v3 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
    v4 = mk_fn120(&((*v0)), &(v3));
    v5 = v4;
    v6 = !(v5);
    if (v6) {
        return 0;
    }
    v7 = mk_fn105(&(mk_slice_uint8_t){ .data = (*v1).data, .len = UINT64_C(32) }, UINT64_C(0));
    v8 = (mk_a4_uint64_t){ .data = { UINT64_C(17562291160714782033), UINT64_C(13611842547513532036), UINT64_C(18446744073709551615), UINT64_C(18446744069414584320) } };
    v9 = mk_fn90(v7, v8);
    v10 = v9;
    for (size_t i = 0; i < 97; ++i) {
        v11.data[i] = UINT64_C(0);
    }
    v12 = UINT64_C(0);
    v13 = UINT64_C(32);
    v14 = v12;
    for (;;) {
        v15 = ((uint64_t)(v14) < (uint64_t)(v13));
        if (!(v15)) break;
        v16 = v14;
        v17 = mk_i_narrow((uint64_t)(v14) + (uint64_t)(UINT64_C(1)), 64);
        v14 = v17;
        v18 = (v16) % UINT64_C(97);
        v11.data[v18] = UINT64_C(1);
        v19 = mk_i_narrow((uint64_t)(UINT64_C(33)) + (uint64_t)(v16), 64);
        v20 = (v19) % UINT64_C(97);
        v21 = (v16) % UINT64_C(32);
        v22 = (*v0).data[v21];
        v11.data[v20] = v22;
    }
    (void)mk_fn106(v10, &(mk_slice_uint8_t){ .data = v11.data, .len = UINT64_C(97) }, UINT64_C(65));
    for (size_t i = 0; i < 32; ++i) {
        v23.data[i] = UINT64_C(1);
    }
    for (size_t i = 0; i < 32; ++i) {
        v24.data[i] = UINT64_C(0);
    }
    v25 = (UINT64_C(32)) % UINT64_C(97);
    v11.data[v25] = UINT64_C(0);
    v26 = mk_fn126(&(v24), &(mk_slice_uint8_t){ .data = v11.data, .len = UINT64_C(97) }, UINT64_C(97));
    v24 = v26;
    v27 = mk_fn126(&(v24), &(mk_slice_uint8_t){ .data = v23.data, .len = UINT64_C(32) }, UINT64_C(32));
    v23 = v27;
    v28 = UINT64_C(0);
    v29 = UINT64_C(32);
    v30 = v28;
    for (;;) {
        v31 = ((uint64_t)(v30) < (uint64_t)(v29));
        if (!(v31)) break;
        v32 = v30;
        v33 = mk_i_narrow((uint64_t)(v30) + (uint64_t)(UINT64_C(1)), 64);
        v30 = v33;
        v34 = (v32) % UINT64_C(97);
        v35 = (v32) % UINT64_C(32);
        v36 = v23.data[v35];
        v11.data[v34] = v36;
    }
    v37 = (UINT64_C(32)) % UINT64_C(97);
    v11.data[v37] = UINT64_C(1);
    v38 = mk_fn126(&(v24), &(mk_slice_uint8_t){ .data = v11.data, .len = UINT64_C(97) }, UINT64_C(97));
    v24 = v38;
    v39 = mk_fn126(&(v24), &(mk_slice_uint8_t){ .data = v23.data, .len = UINT64_C(32) }, UINT64_C(32));
    v23 = v39;
    for (size_t i = 0; i < 33; ++i) {
        v40.data[i] = UINT64_C(0);
    }
    v41 = UINT64_C(0);
    v42 = UINT64_C(64);
    v43 = v41;
    for (;;) {
        v44 = ((uint64_t)(v43) < (uint64_t)(v42));
        if (!(v44)) break;
        v45 = v43;
        v46 = mk_i_narrow((uint64_t)(v43) + (uint64_t)(UINT64_C(1)), 64);
        v43 = v46;
        v47 = mk_fn126(&(v24), &(mk_slice_uint8_t){ .data = v23.data, .len = UINT64_C(32) }, UINT64_C(32));
        v23 = v47;
        v48 = (mk_a4_uint64_t){ .data = { UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0) } };
        v49 = mk_fn120(&(v23), &(v48));
        v50 = v49;
        if (v50) {
            (*v2) = v23;
            return 1;
        }
        v51 = UINT64_C(0);
        v52 = UINT64_C(32);
        v53 = v51;
        for (;;) {
            v54 = ((uint64_t)(v53) < (uint64_t)(v52));
            if (!(v54)) break;
            v55 = v53;
            v56 = mk_i_narrow((uint64_t)(v53) + (uint64_t)(UINT64_C(1)), 64);
            v53 = v56;
            v57 = (v55) % UINT64_C(33);
            v58 = (v55) % UINT64_C(32);
            v59 = v23.data[v58];
            v40.data[v57] = v59;
        }
        v60 = (UINT64_C(32)) % UINT64_C(33);
        v40.data[v60] = UINT64_C(0);
        v61 = mk_fn126(&(v24), &(mk_slice_uint8_t){ .data = v40.data, .len = UINT64_C(33) }, UINT64_C(33));
        v24 = v61;
        v62 = mk_fn126(&(v24), &(mk_slice_uint8_t){ .data = v23.data, .len = UINT64_C(32) }, UINT64_C(32));
        v23 = v62;
    }
    return 0;
}
static uint8_t mk_fn128(mk_a32_uint8_t *v0, mk_a32_uint8_t *v1, mk_a64_uint8_t *restrict v2) {
    (void)&v0;
    (void)&v1;
    (void)&v2;
    mk_a32_uint8_t v3;
    (void)&v3;
    uint8_t v4;
    (void)&v4;
    uint8_t v5;
    (void)&v5;
    uint8_t v6;
    (void)&v6;
    uint8_t v7;
    (void)&v7;
    uint8_t v8;
    (void)&v8;
    for (size_t i = 0; i < 32; ++i) {
        v3.data[i] = UINT64_C(0);
    }
    v4 = mk_fn127(&((*v0)), &((*v1)), &(v3));
    v5 = v4;
    v6 = !(v5);
    if (v6) {
        return 0;
    }
    v7 = mk_fn125(&((*v0)), &((*v1)), &(v3), &((*v2)));
    v8 = v7;
    return v8;
}
static __attribute__((unused)) void mk_library_inventory(void) {
    (void)&mk_fn5;
    (void)&mk_fn6;
    (void)&mk_fn7;
    (void)&mk_fn8;
    (void)&mk_fn9;
    (void)&mk_fn10;
    (void)&mk_fn11;
    (void)&mk_fn12;
    (void)&mk_fn13;
    (void)&mk_fn14;
    (void)&mk_fn15;
    (void)&mk_fn16;
    (void)&mk_fn17;
    (void)&mk_fn18;
    (void)&mk_fn19;
    (void)&mk_fn20;
    (void)&mk_fn21;
    (void)&mk_fn22;
    (void)&mk_fn23;
    (void)&mk_fn24;
    (void)&mk_fn25;
    (void)&mk_fn26;
    (void)&mk_fn27;
    (void)&mk_fn28;
    (void)&mk_fn29;
    (void)&mk_fn30;
    (void)&mk_fn31;
    (void)&mk_fn32;
    (void)&mk_fn33;
    (void)&mk_fn34;
    (void)&mk_fn35;
    (void)&mk_fn36;
    (void)&mk_fn37;
    (void)&mk_fn38;
    (void)&mk_fn39;
    (void)&mk_fn40;
    (void)&mk_fn41;
    (void)&mk_fn42;
    (void)&mk_fn43;
    (void)&mk_fn44;
    (void)&mk_fn45;
    (void)&mk_fn46;
    (void)&mk_fn47;
    (void)&mk_fn48;
    (void)&mk_fn49;
    (void)&mk_fn50;
    (void)&mk_fn51;
    (void)&mk_fn52;
    (void)&mk_fn53;
    (void)&mk_fn54;
    (void)&mk_fn55;
    (void)&mk_fn56;
    (void)&mk_fn57;
    (void)&mk_fn58;
    (void)&mk_fn59;
    (void)&mk_fn60;
    (void)&mk_fn61;
    (void)&mk_fn62;
    (void)&mk_fn63;
    (void)&mk_fn64;
    (void)&mk_fn65;
    (void)&mk_fn66;
    (void)&mk_fn67;
    (void)&mk_fn68;
    (void)&mk_fn69;
    (void)&mk_fn70;
    (void)&mk_fn71;
    (void)&mk_fn72;
    (void)&mk_fn73;
    (void)&mk_fn74;
    (void)&mk_fn75;
    (void)&mk_fn76;
    (void)&mk_fn77;
    (void)&mk_fn78;
    (void)&mk_fn79;
    (void)&mk_fn80;
    (void)&mk_fn81;
    (void)&mk_fn82;
    (void)&mk_fn83;
    (void)&mk_fn84;
    (void)&mk_fn85;
    (void)&mk_fn86;
    (void)&mk_fn87;
    (void)&mk_fn88;
    (void)&mk_fn89;
    (void)&mk_fn90;
    (void)&mk_fn91;
    (void)&mk_fn92;
    (void)&mk_fn93;
    (void)&mk_fn94;
    (void)&mk_fn95;
    (void)&mk_fn96;
    (void)&mk_fn97;
    (void)&mk_fn98;
    (void)&mk_fn99;
    (void)&mk_fn100;
    (void)&mk_fn101;
    (void)&mk_fn102;
    (void)&mk_fn103;
    (void)&mk_fn104;
    (void)&mk_fn105;
    (void)&mk_fn106;
    (void)&mk_fn107;
    (void)&mk_fn108;
    (void)&mk_fn109;
    (void)&mk_fn110;
    (void)&mk_fn111;
    (void)&mk_fn112;
    (void)&mk_fn113;
    (void)&mk_fn114;
    (void)&mk_fn115;
    (void)&mk_fn116;
    (void)&mk_fn117;
    (void)&mk_fn118;
    (void)&mk_fn119;
    (void)&mk_fn120;
    (void)&mk_fn121;
    (void)&mk_fn122;
    (void)&mk_fn123;
    (void)&mk_fn124;
    (void)&mk_fn125;
    (void)&mk_fn126;
    (void)&mk_fn127;
    (void)&mk_fn128;
}
__attribute__((visibility("default"))) uint8_t makoto_4p256_4p256_public_key_valid(const mk_slice_uint8_t *v0) {
    return mk_fn66((mk_slice_uint8_t *)v0);
}
__attribute__((visibility("default"))) uint8_t makoto_4p256_4p256_public_key_uncompressed(const mk_slice_uint8_t *v0, mk_a65_uint8_t *v1) {
    return mk_fn67((mk_slice_uint8_t *)v0, v1);
}
__attribute__((visibility("default"))) uint8_t makoto_4p256_4p256_public_key_compressed(const mk_slice_uint8_t *v0, mk_a33_uint8_t *v1) {
    return mk_fn68((mk_slice_uint8_t *)v0, v1);
}
__attribute__((visibility("default"))) uint8_t makoto_4p256_4p256_public_key_from_coordinates(const mk_a32_uint8_t *v0, const mk_a32_uint8_t *v1, mk_a65_uint8_t *v2) {
    return mk_fn69((mk_a32_uint8_t *)v0, (mk_a32_uint8_t *)v1, v2);
}
__attribute__((visibility("default"))) uint8_t makoto_4p256_4p256_secret_key_valid(const mk_a32_uint8_t *v0) {
    return mk_fn70((mk_a32_uint8_t *)v0);
}
__attribute__((visibility("default"))) uint8_t makoto_4p256_4p256_public_key_from_secret(const mk_a32_uint8_t *v0, mk_a65_uint8_t *v1) {
    return mk_fn71((mk_a32_uint8_t *)v0, v1);
}
__attribute__((visibility("default"))) uint8_t makoto_4p256_4p256_verify_prehashed(const mk_slice_uint8_t *v0, const mk_a32_uint8_t *v1, const mk_a32_uint8_t *v2, const mk_a32_uint8_t *v3) {
    return mk_fn72((mk_slice_uint8_t *)v0, (mk_a32_uint8_t *)v1, (mk_a32_uint8_t *)v2, (mk_a32_uint8_t *)v3);
}
__attribute__((visibility("default"))) uint8_t makoto_4p256_4p256_verify_prehashed_low_s(const mk_slice_uint8_t *v0, const mk_a32_uint8_t *v1, const mk_a32_uint8_t *v2, const mk_a32_uint8_t *v3) {
    return mk_fn73((mk_slice_uint8_t *)v0, (mk_a32_uint8_t *)v1, (mk_a32_uint8_t *)v2, (mk_a32_uint8_t *)v3);
}
__attribute__((visibility("default"))) uint8_t makoto_4p256_4p256_verify_prehashed_raw(const mk_slice_uint8_t *v0, const mk_a32_uint8_t *v1, const mk_slice_uint8_t *v2) {
    return mk_fn74((mk_slice_uint8_t *)v0, (mk_a32_uint8_t *)v1, (mk_slice_uint8_t *)v2);
}
__attribute__((visibility("default"))) uint8_t makoto_4p256_4p256_verify_prehashed_der(const mk_slice_uint8_t *v0, const mk_a32_uint8_t *v1, const mk_slice_uint8_t *v2) {
    return mk_fn75((mk_slice_uint8_t *)v0, (mk_a32_uint8_t *)v1, (mk_slice_uint8_t *)v2);
}
__attribute__((visibility("default"))) uint8_t makoto_4p256_4p256_der_to_raw(const mk_slice_uint8_t *v0, mk_a64_uint8_t *v1) {
    return mk_fn76((mk_slice_uint8_t *)v0, v1);
}
__attribute__((visibility("default"))) uint64_t makoto_4p256_4p256_raw_to_der(const mk_a64_uint8_t *v0, mk_a72_uint8_t *v1) {
    return mk_fn77((mk_a64_uint8_t *)v0, v1);
}
__attribute__((visibility("default"))) uint8_t makoto_4p256_4p256_sign_prehashed(const mk_a32_uint8_t *v0, const mk_a32_uint8_t *v1, const mk_a32_uint8_t *v2, mk_a64_uint8_t *v3) {
    return mk_fn78((mk_a32_uint8_t *)v0, (mk_a32_uint8_t *)v1, (mk_a32_uint8_t *)v2, v3);
}
__attribute__((visibility("default"))) uint8_t makoto_4p256_4p256_rfc6979_nonce(const mk_a32_uint8_t *v0, const mk_a32_uint8_t *v1, mk_a32_uint8_t *v2) {
    return mk_fn79((mk_a32_uint8_t *)v0, (mk_a32_uint8_t *)v1, v2);
}
__attribute__((visibility("default"))) uint8_t makoto_4p256_4p256_sign_prehashed_rfc6979(const mk_a32_uint8_t *v0, const mk_a32_uint8_t *v1, mk_a64_uint8_t *v2) {
    return mk_fn80((mk_a32_uint8_t *)v0, (mk_a32_uint8_t *)v1, v2);
}
__attribute__((visibility("default"))) uint8_t makoto_4p256_4p256_verify_sha256(const mk_slice_uint8_t *v0, const mk_slice_uint8_t *v1, const mk_a32_uint8_t *v2, const mk_a32_uint8_t *v3) {
    return mk_fn81((mk_slice_uint8_t *)v0, (mk_slice_uint8_t *)v1, (mk_a32_uint8_t *)v2, (mk_a32_uint8_t *)v3);
}
__attribute__((visibility("default"))) uint8_t makoto_4p256_4p256_sign_sha256(const mk_a32_uint8_t *v0, const mk_slice_uint8_t *v1, mk_a64_uint8_t *v2) {
    return mk_fn82((mk_a32_uint8_t *)v0, (mk_slice_uint8_t *)v1, v2);
}
