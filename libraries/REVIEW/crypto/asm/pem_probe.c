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


typedef struct { uint8_t sentinel; } mk_unit;
_Static_assert(sizeof(mk_unit) == 1, "mk_unit layout");
typedef struct { uint32_t tag; } mk_e0;
_Static_assert(offsetof(mk_e0, tag) == 0 && sizeof(mk_e0) == 4, "mk_e0 layout");
typedef struct { uint32_t tag; union { struct { uint64_t f0; } v0; struct { mk_e0 f0; } v1; } u; } mk_e5;
_Static_assert(offsetof(mk_e5, tag) == 0, "mk_e5 layout");
typedef struct { uint8_t *data; uint64_t len; } mk_slice_uint8_t;
_Static_assert(offsetof(mk_slice_uint8_t, data) == 0 && offsetof(mk_slice_uint8_t, len) == 8 && sizeof(mk_slice_uint8_t) == 16, "mk_slice_uint8_t layout");
typedef struct { uint8_t f0; mk_e0 f1; uint64_t f2; } mk_s4;
_Static_assert(offsetof(mk_s4, f0) == 0, "mk_s4 layout");
typedef struct { uint8_t f0; uint8_t f1; uint64_t f2; uint64_t f3; } mk_s1;
_Static_assert(offsetof(mk_s1, f0) == 0, "mk_s1 layout");
typedef struct { uint8_t data[12]; } mk_a12_uint8_t;
_Static_assert(offsetof(mk_a12_uint8_t, data) == 0 && sizeof(mk_a12_uint8_t) == 12 * sizeof(uint8_t), "mk_a12_uint8_t layout");
typedef struct { uint8_t data[16]; } mk_a16_uint8_t;
_Static_assert(offsetof(mk_a16_uint8_t, data) == 0 && sizeof(mk_a16_uint8_t) == 16 * sizeof(uint8_t), "mk_a16_uint8_t layout");
typedef struct { uint8_t data[3]; } mk_a3_uint8_t;
_Static_assert(offsetof(mk_a3_uint8_t, data) == 0 && sizeof(mk_a3_uint8_t) == 3 * sizeof(uint8_t), "mk_a3_uint8_t layout");
typedef struct { uint8_t data[27]; } mk_a27_uint8_t;
_Static_assert(offsetof(mk_a27_uint8_t, data) == 0 && sizeof(mk_a27_uint8_t) == 27 * sizeof(uint8_t), "mk_a27_uint8_t layout");
typedef struct { uint8_t f0; mk_e0 f1; uint64_t f2; uint64_t f3; uint8_t f4; } mk_s3;
_Static_assert(offsetof(mk_s3, f0) == 0, "mk_s3 layout");
typedef struct { uint8_t data[256]; } mk_a256_uint8_t;
_Static_assert(offsetof(mk_a256_uint8_t, data) == 0 && sizeof(mk_a256_uint8_t) == 256 * sizeof(uint8_t), "mk_a256_uint8_t layout");
typedef struct { uint8_t data[10]; } mk_a10_uint8_t;
_Static_assert(offsetof(mk_a10_uint8_t, data) == 0 && sizeof(mk_a10_uint8_t) == 10 * sizeof(uint8_t), "mk_a10_uint8_t layout");
typedef struct { uint8_t data[11]; } mk_a11_uint8_t;
_Static_assert(offsetof(mk_a11_uint8_t, data) == 0 && sizeof(mk_a11_uint8_t) == 11 * sizeof(uint8_t), "mk_a11_uint8_t layout");
typedef struct { uint8_t data[14]; } mk_a14_uint8_t;
_Static_assert(offsetof(mk_a14_uint8_t, data) == 0 && sizeof(mk_a14_uint8_t) == 14 * sizeof(uint8_t), "mk_a14_uint8_t layout");
typedef struct { uint8_t f0; mk_e0 f1; uint64_t f2; uint64_t f3; } mk_s2;
_Static_assert(offsetof(mk_s2, f0) == 0, "mk_s2 layout");
typedef struct { uint8_t data[5]; } mk_a5_uint8_t;
_Static_assert(offsetof(mk_a5_uint8_t, data) == 0 && sizeof(mk_a5_uint8_t) == 5 * sizeof(uint8_t), "mk_a5_uint8_t layout");
typedef struct { uint8_t data[9]; } mk_a9_uint8_t;
_Static_assert(offsetof(mk_a9_uint8_t, data) == 0 && sizeof(mk_a9_uint8_t) == 9 * sizeof(uint8_t), "mk_a9_uint8_t layout");
typedef struct { uint8_t data[32]; } mk_a32_uint8_t;
_Static_assert(offsetof(mk_a32_uint8_t, data) == 0 && sizeof(mk_a32_uint8_t) == 32 * sizeof(uint8_t), "mk_a32_uint8_t layout");
typedef struct { uint8_t data[19]; } mk_a19_uint8_t;
_Static_assert(offsetof(mk_a19_uint8_t, data) == 0 && sizeof(mk_a19_uint8_t) == 19 * sizeof(uint8_t), "mk_a19_uint8_t layout");

static const mk_a12_uint8_t mk_const1 = { .data = { UINT64_C(48), UINT64_C(42), UINT64_C(48), UINT64_C(5), UINT64_C(6), UINT64_C(3), UINT64_C(43), UINT64_C(101), UINT64_C(112), UINT64_C(3), UINT64_C(33), UINT64_C(0) } };
static const mk_a16_uint8_t mk_const2 = { .data = { UINT64_C(48), UINT64_C(46), UINT64_C(2), UINT64_C(1), UINT64_C(0), UINT64_C(48), UINT64_C(5), UINT64_C(6), UINT64_C(3), UINT64_C(43), UINT64_C(101), UINT64_C(112), UINT64_C(4), UINT64_C(34), UINT64_C(4), UINT64_C(32) } };
static const mk_a16_uint8_t mk_const3 = { .data = { UINT64_C(48), UINT64_C(81), UINT64_C(2), UINT64_C(1), UINT64_C(1), UINT64_C(48), UINT64_C(5), UINT64_C(6), UINT64_C(3), UINT64_C(43), UINT64_C(101), UINT64_C(112), UINT64_C(4), UINT64_C(34), UINT64_C(4), UINT64_C(32) } };
static const mk_a3_uint8_t mk_const4 = { .data = { UINT64_C(129), UINT64_C(33), UINT64_C(0) } };
static const mk_a27_uint8_t mk_const5 = { .data = { UINT64_C(48), UINT64_C(89), UINT64_C(48), UINT64_C(19), UINT64_C(6), UINT64_C(7), UINT64_C(42), UINT64_C(134), UINT64_C(72), UINT64_C(206), UINT64_C(61), UINT64_C(2), UINT64_C(1), UINT64_C(6), UINT64_C(8), UINT64_C(42), UINT64_C(134), UINT64_C(72), UINT64_C(206), UINT64_C(61), UINT64_C(3), UINT64_C(1), UINT64_C(7), UINT64_C(3), UINT64_C(66), UINT64_C(0), UINT64_C(4) } };
static const mk_a19_uint8_t mk_const6 = { .data = { UINT64_C(6), UINT64_C(7), UINT64_C(42), UINT64_C(134), UINT64_C(72), UINT64_C(206), UINT64_C(61), UINT64_C(2), UINT64_C(1), UINT64_C(6), UINT64_C(8), UINT64_C(42), UINT64_C(134), UINT64_C(72), UINT64_C(206), UINT64_C(61), UINT64_C(3), UINT64_C(1), UINT64_C(7) } };
static const mk_a10_uint8_t mk_const7 = { .data = { UINT64_C(6), UINT64_C(8), UINT64_C(42), UINT64_C(134), UINT64_C(72), UINT64_C(206), UINT64_C(61), UINT64_C(3), UINT64_C(1), UINT64_C(7) } };
static const mk_a10_uint8_t mk_const9 = { .data = { UINT64_C(80), UINT64_C(85), UINT64_C(66), UINT64_C(76), UINT64_C(73), UINT64_C(67), UINT64_C(32), UINT64_C(75), UINT64_C(69), UINT64_C(89) } };
static const mk_a11_uint8_t mk_const10 = { .data = { UINT64_C(80), UINT64_C(82), UINT64_C(73), UINT64_C(86), UINT64_C(65), UINT64_C(84), UINT64_C(69), UINT64_C(32), UINT64_C(75), UINT64_C(69), UINT64_C(89) } };
static const mk_a14_uint8_t mk_const11 = { .data = { UINT64_C(69), UINT64_C(67), UINT64_C(32), UINT64_C(80), UINT64_C(82), UINT64_C(73), UINT64_C(86), UINT64_C(65), UINT64_C(84), UINT64_C(69), UINT64_C(32), UINT64_C(75), UINT64_C(69), UINT64_C(89) } };
static const mk_a11_uint8_t mk_const12 = { .data = { UINT64_C(45), UINT64_C(45), UINT64_C(45), UINT64_C(45), UINT64_C(45), UINT64_C(66), UINT64_C(69), UINT64_C(71), UINT64_C(73), UINT64_C(78), UINT64_C(32) } };
static const mk_a9_uint8_t mk_const13 = { .data = { UINT64_C(45), UINT64_C(45), UINT64_C(45), UINT64_C(45), UINT64_C(45), UINT64_C(69), UINT64_C(78), UINT64_C(68), UINT64_C(32) } };
static const mk_a5_uint8_t mk_const14 = { .data = { UINT64_C(45), UINT64_C(45), UINT64_C(45), UINT64_C(45), UINT64_C(45) } };
static mk_unit mk_fn5(void);
static mk_e5 mk_fn6(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2);
static uint64_t mk_fn7(uint64_t v0, uint64_t v1);
static mk_e5 mk_fn8(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2);
static mk_s1 mk_fn9(mk_slice_uint8_t *v0, uint64_t v1, uint64_t v2);
static mk_e5 mk_fn10(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1);
static mk_e5 mk_fn11(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2);
static mk_e5 mk_fn12(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1);
static mk_e5 mk_fn13(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2);
static mk_e5 mk_fn14(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2);
static mk_e5 mk_fn15(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1);
static mk_e5 mk_fn16(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2);
static mk_e5 mk_fn17(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1);
static mk_e5 mk_fn18(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2);
static mk_e5 mk_fn19(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2);
static uint8_t mk_fn20(uint8_t v0);
static uint8_t mk_fn21(mk_slice_uint8_t *v0);
static uint8_t mk_fn22(mk_slice_uint8_t *v0, uint64_t v1, mk_slice_uint8_t *v2);
static uint8_t mk_fn23(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1);
static mk_unit mk_fn24(mk_slice_uint8_t *v0, uint64_t v1, mk_slice_uint8_t *v2, uint64_t v3);
uint64_t mk_fn25(uint8_t v0);
static uint8_t mk_fn26(uint64_t v0);
static uint64_t mk_fn27(mk_slice_uint8_t *v0, uint64_t v1, uint64_t v2, uint64_t v3);
static mk_s2 mk_fn28(mk_slice_uint8_t *v0, uint64_t v1, uint64_t v2);
static mk_unit mk_fn29(mk_slice_uint8_t *v0, uint64_t v1, uint64_t v2, uint64_t v3, mk_slice_uint8_t *v4, uint64_t v5);
static mk_s4 mk_fn30(mk_e0 v0);
static mk_s4 mk_fn31(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2);
static uint64_t mk_fn32(mk_slice_uint8_t *v0, uint64_t v1, uint64_t v2, uint8_t v3);
static uint64_t mk_fn33(mk_slice_uint8_t *v0, uint64_t v1, uint64_t v2, mk_slice_uint8_t *v3);
static uint64_t mk_fn34(mk_slice_uint8_t *v0, uint64_t v1, uint64_t v2, uint64_t v3, uint8_t v4);
static uint64_t mk_fn35(mk_slice_uint8_t *v0, uint64_t v1, uint64_t v2, mk_slice_uint8_t *v3, uint64_t v4);
static uint64_t mk_fn36(mk_slice_uint8_t *v0, uint64_t v1);
static mk_s4 mk_fn37(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2);
uint8_t mk_fn38(mk_slice_uint8_t *v0, uint64_t v1);
static mk_s3 mk_fn39(mk_e0 v0);
static mk_s3 mk_fn40(mk_slice_uint8_t *v0, uint64_t v1, uint64_t v2);
static mk_e5 mk_fn41(mk_slice_uint8_t *v0, mk_s3 v1, mk_slice_uint8_t *v2, mk_slice_uint8_t *v3);
static mk_s3 mk_fn42(mk_slice_uint8_t *v0);

static inline uint64_t mk_i_mask(unsigned width) {
    return UINT64_MAX >> ((64U - width) & 63U);
}

static inline uint64_t mk_i_narrow(uint64_t x, unsigned width) {
    return x & mk_i_mask(width);
}

static inline uint64_t mk_i_udivrem(uint64_t a, uint64_t b, int remainder) {
    if (b == 0) return 0;
    return remainder ? a % b : a / b;
}



static mk_unit mk_fn5(void) {
    return (mk_unit){0};
}
static mk_e5 mk_fn6(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    mk_slice_uint8_t view2 = *v2;
    v2 = &view2;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_e0 v7;
    MK_UNUSED_LOCAL mk_e5 v8, v10;
    MK_UNUSED_LOCAL mk_s4 v3, v4;
    MK_UNUSED_LOCAL uint64_t v9;
    MK_UNUSED_LOCAL uint8_t v5, v6;
    v3 = mk_fn31(&((*v0)), &((*v1)), &((*v2)));
    v4 = v3;
    v5 = v4.f0;
    v6 = !(v5);
    if (v6) {
        v7 = v4.f1;
        v8 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v7 } } };
        return v8;
    }
    v9 = v4.f2;
    v10 = (mk_e5){ .tag = UINT32_C(0), .u = { .v0 = { v9 } } };
    return v10;
}
static uint64_t mk_fn7(uint64_t v0, uint64_t v1) {
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL uint64_t v9, v10, v11, v12, v13, v14, v15, v16, v17;
    MK_UNUSED_LOCAL uint8_t v2, v3, v4, v5, v6, v7, v8;
    v2 = ((uint64_t)(v0) < (uint64_t)(UINT64_C(1)));
    if (v2) {
        v3 = 1;
    }
    else {
        v4 = ((uint64_t)(v0) > (uint64_t)(UINT64_C(64)));
        v3 = v4;
    }
    if (v3) {
        v5 = 1;
    }
    else {
        v6 = ((uint64_t)(v1) < (uint64_t)(UINT64_C(1)));
        v5 = v6;
    }
    if (v5) {
        v7 = 1;
    }
    else {
        v8 = ((uint64_t)(v1) > (uint64_t)(UINT64_C(16777216)));
        v7 = v8;
    }
    if (v7) {
        return UINT64_C(0);
    }
    v9 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(UINT64_C(2)), 64);
    v10 = mk_i_udivrem(v9, UINT64_C(3), 0);
    v11 = mk_i_narrow((uint64_t)(UINT64_C(4)) * (uint64_t)(v10), 64);
    v12 = mk_i_narrow((uint64_t)(UINT64_C(2)) * (uint64_t)(v0), 64);
    v13 = mk_i_narrow((uint64_t)(UINT64_C(32)) + (uint64_t)(v12), 64);
    v14 = mk_i_narrow((uint64_t)(v13) + (uint64_t)(v11), 64);
    v15 = mk_i_narrow((uint64_t)(v11) + (uint64_t)(UINT64_C(63)), 64);
    v16 = mk_i_udivrem(v15, UINT64_C(64), 0);
    v17 = mk_i_narrow((uint64_t)(v14) + (uint64_t)(v16), 64);
    return v17;
}
static mk_e5 mk_fn8(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    mk_slice_uint8_t view2 = *v2;
    v2 = &view2;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_e0 v7;
    MK_UNUSED_LOCAL mk_e5 v8, v10;
    MK_UNUSED_LOCAL mk_s4 v3, v4;
    MK_UNUSED_LOCAL uint64_t v9;
    MK_UNUSED_LOCAL uint8_t v5, v6;
    v3 = mk_fn37(&((*v0)), &((*v1)), &((*v2)));
    v4 = v3;
    v5 = v4.f0;
    v6 = !(v5);
    if (v6) {
        v7 = v4.f1;
        v8 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v7 } } };
        return v8;
    }
    v9 = v4.f2;
    v10 = (mk_e5){ .tag = UINT32_C(0), .u = { .v0 = { v9 } } };
    return v10;
}
static mk_s1 mk_fn9(mk_slice_uint8_t *v0, uint64_t v1, uint64_t v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_s1 v10, v15, v31, v36, v50, v55, v57;
    MK_UNUSED_LOCAL uint64_t v3, v8, v11, v16, v17, v19, v20, v23, v28, v29, v32, v33, v37, v38, v40, v41;
    MK_UNUSED_LOCAL uint64_t v42, v43, v45, v46, v47, v48, v51, v52, v53, v56;
    MK_UNUSED_LOCAL uint8_t v4, v5, v6, v7, v9, v12, v13, v14, v18, v21, v22, v24, v25, v26, v27, v30;
    MK_UNUSED_LOCAL uint8_t v34, v35, v39, v44, v49, v54;
    v3 = ((*v0)).len;
    v4 = ((uint64_t)(v2) > (uint64_t)(v3));
    if (v4) {
        v5 = 1;
    }
    else {
        v6 = ((uint64_t)(v1) >= (uint64_t)(v2));
        v5 = v6;
    }
    if (v5) {
        v7 = 1;
    }
    else {
        v8 = mk_i_narrow((uint64_t)(v2) - (uint64_t)(v1), 64);
        v9 = ((uint64_t)(v8) < (uint64_t)(UINT64_C(2)));
        v7 = v9;
    }
    if (v7) {
        v10 = (mk_s1){ 0, UINT64_C(0), UINT64_C(0), UINT64_C(0) };
        return v10;
    }
    v11 = ((v1) < ((*v0)).len ? (v1) : (v1) % (((*v0)).len + (((*v0)).len == 0)));
    v12 = (*v0).data[v11];
    v13 = mk_i_udivrem(v12, UINT64_C(32), 1);
    v14 = ((v13) == (UINT64_C(31)));
    if (v14) {
        v15 = (mk_s1){ 0, UINT64_C(0), UINT64_C(0), UINT64_C(0) };
        return v15;
    }
    v16 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(UINT64_C(1)), 64);
    v17 = ((v16) < ((*v0)).len ? (v16) : (v16) % (((*v0)).len + (((*v0)).len == 0)));
    v18 = (*v0).data[v17];
    v19 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(UINT64_C(2)), 64);
    v20 = mk_i_narrow((uint64_t)(v18), 64);
    v21 = ((uint64_t)(v18) >= (uint64_t)(UINT64_C(128)));
    if (v21) {
        v22 = mk_i_narrow((uint64_t)(v18) - (uint64_t)(UINT64_C(128)), 8);
        v23 = mk_i_narrow((uint64_t)(v22), 64);
        v24 = ((uint64_t)(v23) < (uint64_t)(UINT64_C(1)));
        if (v24) {
            v25 = 1;
        }
        else {
            v26 = ((uint64_t)(v23) > (uint64_t)(UINT64_C(4)));
            v25 = v26;
        }
        if (v25) {
            v27 = 1;
        }
        else {
            v28 = mk_i_narrow((uint64_t)(v2) - (uint64_t)(v1), 64);
            v29 = mk_i_narrow((uint64_t)(v28) - (uint64_t)(UINT64_C(2)), 64);
            v30 = ((uint64_t)(v29) < (uint64_t)(v23));
            v27 = v30;
        }
        if (v27) {
            v31 = (mk_s1){ 0, UINT64_C(0), UINT64_C(0), UINT64_C(0) };
            return v31;
        }
        v32 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(UINT64_C(2)), 64);
        v33 = ((v32) < ((*v0)).len ? (v32) : (v32) % (((*v0)).len + (((*v0)).len == 0)));
        v34 = (*v0).data[v33];
        v35 = ((v34) == (UINT64_C(0)));
        if (v35) {
            v36 = (mk_s1){ 0, UINT64_C(0), UINT64_C(0), UINT64_C(0) };
            return v36;
        }
        v37 = UINT64_C(0);
        v38 = UINT64_C(0);
        for (;;) {
            v39 = ((uint64_t)(v38) < (uint64_t)(v23));
            if (!(v39)) break;
            v40 = mk_i_narrow((uint64_t)(v37) * (uint64_t)(UINT64_C(256)), 64);
            v41 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(UINT64_C(2)), 64);
            v42 = mk_i_narrow((uint64_t)(v41) + (uint64_t)(v38), 64);
            v43 = ((v42) < ((*v0)).len ? (v42) : (v42) % (((*v0)).len + (((*v0)).len == 0)));
            v44 = (*v0).data[v43];
            v45 = mk_i_narrow((uint64_t)(v44), 64);
            v46 = mk_i_narrow((uint64_t)(v40) + (uint64_t)(v45), 64);
            v37 = v46;
            v47 = v38;
            v48 = mk_i_narrow((uint64_t)(v47) + (uint64_t)(UINT64_C(1)), 64);
            v38 = v48;
        }
        v49 = ((uint64_t)(v37) < (uint64_t)(UINT64_C(128)));
        if (v49) {
            v50 = (mk_s1){ 0, UINT64_C(0), UINT64_C(0), UINT64_C(0) };
            return v50;
        }
        v51 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(UINT64_C(2)), 64);
        v52 = mk_i_narrow((uint64_t)(v51) + (uint64_t)(v23), 64);
        v19 = v52;
        v20 = v37;
    }
    v53 = mk_i_narrow((uint64_t)(v2) - (uint64_t)(v19), 64);
    v54 = ((uint64_t)(v20) > (uint64_t)(v53));
    if (v54) {
        v55 = (mk_s1){ 0, UINT64_C(0), UINT64_C(0), UINT64_C(0) };
        return v55;
    }
    v56 = mk_i_narrow((uint64_t)(v19) + (uint64_t)(v20), 64);
    v57 = (mk_s1){ 1, v12, v19, v56 };
    return v57;
}
static mk_e5 mk_fn10(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_e0 v4, v8, v12;
    MK_UNUSED_LOCAL mk_e5 v5, v9, v13, v14;
    MK_UNUSED_LOCAL uint64_t v2, v10;
    MK_UNUSED_LOCAL uint8_t v3, v6, v7, v11;
    v2 = ((*v0)).len;
    v3 = !(((v2) == (UINT64_C(44))));
    if (v3) {
        v4 = (mk_e0){ .tag = UINT32_C(7) };
        v5 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v4 } } };
        return v5;
    }
    v6 = mk_fn23(&((*v0)), &(mk_slice_uint8_t){ .data = (uint8_t *)mk_const1.data, .len = UINT64_C(12) });
    v7 = !(v6);
    if (v7) {
        v8 = (mk_e0){ .tag = UINT32_C(9) };
        v9 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v8 } } };
        return v9;
    }
    v10 = ((*v1)).len;
    v11 = ((uint64_t)(v10) < (uint64_t)(UINT64_C(32)));
    if (v11) {
        v12 = (mk_e0){ .tag = UINT32_C(5) };
        v13 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v12 } } };
        return v13;
    }
    (void)mk_fn24(&((*v0)), UINT64_C(12), &((*v1)), UINT64_C(32));
    v14 = (mk_e5){ .tag = UINT32_C(0), .u = { .v0 = { UINT64_C(32) } } };
    return v14;
}
static mk_e5 mk_fn11(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    mk_slice_uint8_t view2 = *v2;
    v2 = &view2;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_e0 v7, v11, v16, v20, v24, v31;
    MK_UNUSED_LOCAL mk_e5 v8, v12, v13, v17, v21, v25, v32, v33;
    MK_UNUSED_LOCAL uint64_t v3, v9, v14, v26, v29;
    MK_UNUSED_LOCAL uint8_t v4, v5, v6, v10, v15, v18, v19, v22, v23, v27, v28, v30;
    v3 = ((*v0)).len;
    v4 = ((v3) == (UINT64_C(48)));
    if (v4) {
        v5 = mk_fn23(&((*v0)), &(mk_slice_uint8_t){ .data = (uint8_t *)mk_const2.data, .len = UINT64_C(16) });
        v6 = !(v5);
        if (v6) {
            v7 = (mk_e0){ .tag = UINT32_C(9) };
            v8 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v7 } } };
            return v8;
        }
        v9 = ((*v1)).len;
        v10 = ((uint64_t)(v9) < (uint64_t)(UINT64_C(32)));
        if (v10) {
            v11 = (mk_e0){ .tag = UINT32_C(5) };
            v12 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v11 } } };
            return v12;
        }
        (void)mk_fn24(&((*v0)), UINT64_C(16), &((*v1)), UINT64_C(32));
        v13 = (mk_e5){ .tag = UINT32_C(0), .u = { .v0 = { UINT64_C(0) } } };
        return v13;
    }
    v14 = ((*v0)).len;
    v15 = !(((v14) == (UINT64_C(83))));
    if (v15) {
        v16 = (mk_e0){ .tag = UINT32_C(7) };
        v17 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v16 } } };
        return v17;
    }
    v18 = mk_fn23(&((*v0)), &(mk_slice_uint8_t){ .data = (uint8_t *)mk_const3.data, .len = UINT64_C(16) });
    v19 = !(v18);
    if (v19) {
        v20 = (mk_e0){ .tag = UINT32_C(9) };
        v21 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v20 } } };
        return v21;
    }
    v22 = mk_fn22(&((*v0)), UINT64_C(48), &(mk_slice_uint8_t){ .data = (uint8_t *)mk_const4.data, .len = UINT64_C(3) });
    v23 = !(v22);
    if (v23) {
        v24 = (mk_e0){ .tag = UINT32_C(11) };
        v25 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v24 } } };
        return v25;
    }
    v26 = ((*v1)).len;
    v27 = ((uint64_t)(v26) < (uint64_t)(UINT64_C(32)));
    if (v27) {
        v28 = 1;
    }
    else {
        v29 = ((*v2)).len;
        v30 = ((uint64_t)(v29) < (uint64_t)(UINT64_C(32)));
        v28 = v30;
    }
    if (v28) {
        v31 = (mk_e0){ .tag = UINT32_C(5) };
        v32 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v31 } } };
        return v32;
    }
    (void)mk_fn24(&((*v0)), UINT64_C(16), &((*v1)), UINT64_C(32));
    (void)mk_fn24(&((*v0)), UINT64_C(51), &((*v2)), UINT64_C(32));
    v33 = (mk_e5){ .tag = UINT32_C(0), .u = { .v0 = { UINT64_C(32) } } };
    return v33;
}
static mk_e5 mk_fn12(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_e0 v4, v8, v12;
    MK_UNUSED_LOCAL mk_e5 v5, v9, v13, v14;
    MK_UNUSED_LOCAL uint64_t v2, v10;
    MK_UNUSED_LOCAL uint8_t v3, v6, v7, v11;
    v2 = ((*v0)).len;
    v3 = !(((v2) == (UINT64_C(91))));
    if (v3) {
        v4 = (mk_e0){ .tag = UINT32_C(7) };
        v5 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v4 } } };
        return v5;
    }
    v6 = mk_fn23(&((*v0)), &(mk_slice_uint8_t){ .data = (uint8_t *)mk_const5.data, .len = UINT64_C(27) });
    v7 = !(v6);
    if (v7) {
        v8 = (mk_e0){ .tag = UINT32_C(9) };
        v9 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v8 } } };
        return v9;
    }
    v10 = ((*v1)).len;
    v11 = ((uint64_t)(v10) < (uint64_t)(UINT64_C(65)));
    if (v11) {
        v12 = (mk_e0){ .tag = UINT32_C(5) };
        v13 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v12 } } };
        return v13;
    }
    (void)mk_fn24(&((*v0)), UINT64_C(26), &((*v1)), UINT64_C(65));
    v14 = (mk_e5){ .tag = UINT32_C(0), .u = { .v0 = { UINT64_C(65) } } };
    return v14;
}
static mk_e5 mk_fn13(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    mk_slice_uint8_t view2 = *v2;
    v2 = &view2;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_e0 v5;
    MK_UNUSED_LOCAL mk_e5 v6, v9, v10;
    MK_UNUSED_LOCAL mk_s3 v7, v8;
    MK_UNUSED_LOCAL uint64_t v3;
    MK_UNUSED_LOCAL uint8_t v4;
    v3 = ((*v0)).len;
    v4 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(67)));
    if (v4) {
        v5 = (mk_e0){ .tag = UINT32_C(6) };
        v6 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v5 } } };
        return v6;
    }
    v7 = mk_fn42(&((*v0)));
    v8 = v7;
    v9 = mk_fn41(&((*v0)), v8, &((*v1)), &((*v2)));
    v10 = v9;
    return v10;
}
static mk_e5 mk_fn14(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    mk_slice_uint8_t view2 = *v2;
    v2 = &view2;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_e0 v5;
    MK_UNUSED_LOCAL mk_e5 v6, v10, v11;
    MK_UNUSED_LOCAL mk_s3 v8, v9;
    MK_UNUSED_LOCAL uint64_t v3, v7;
    MK_UNUSED_LOCAL uint8_t v4;
    v3 = ((*v0)).len;
    v4 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(39)));
    if (v4) {
        v5 = (mk_e0){ .tag = UINT32_C(6) };
        v6 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v5 } } };
        return v6;
    }
    v7 = ((*v0)).len;
    v8 = mk_fn40(&((*v0)), UINT64_C(0), v7);
    v9 = v8;
    v10 = mk_fn41(&((*v0)), v9, &((*v1)), &((*v2)));
    v11 = v10;
    return v11;
}
static mk_e5 mk_fn15(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a256_uint8_t v2;
    MK_UNUSED_LOCAL mk_e0 v6;
    MK_UNUSED_LOCAL mk_e5 v3, v4, v7, v11, v12;
    MK_UNUSED_LOCAL uint64_t v5, v8, v9, v10;
    for (size_t i = 0; i < 256; ++i) {
        v2.data[i] = UINT64_C(0);
    }
    v3 = mk_fn6(&((*v0)), &(mk_slice_uint8_t){ .data = (uint8_t *)mk_const9.data, .len = UINT64_C(10) }, &(mk_slice_uint8_t){ .data = v2.data, .len = UINT64_C(256) });
    v4 = v3;
    if ((v4).tag == UINT32_C(0)) {
        v5 = (v4).u.v0.f0;
    }
    else {
        v6 = (v4).u.v1.f0;
        v7 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v6 } } };
        return v7;
    }
    v8 = v5;
    v10 = (v8) <= UINT64_C(256) ? (v8) : UINT64_C(256);
    v9 = (UINT64_C(0)) <= v10 ? (UINT64_C(0)) : v10;
    v11 = mk_fn10(&(((mk_slice_uint8_t){ .data = (v2.data) + (v9), .len = (v10) - (v9) })), &((*v1)));
    v12 = v11;
    return v12;
}
static mk_e5 mk_fn16(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    mk_slice_uint8_t view2 = *v2;
    v2 = &view2;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_a256_uint8_t v3;
    MK_UNUSED_LOCAL mk_e0 v7;
    MK_UNUSED_LOCAL mk_e5 v4, v5, v8, v12, v13;
    MK_UNUSED_LOCAL uint64_t v6, v9, v10, v11;
    for (size_t i = 0; i < 256; ++i) {
        v3.data[i] = UINT64_C(0);
    }
    v4 = mk_fn6(&((*v0)), &(mk_slice_uint8_t){ .data = (uint8_t *)mk_const10.data, .len = UINT64_C(11) }, &(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(256) });
    v5 = v4;
    if ((v5).tag == UINT32_C(0)) {
        v6 = (v5).u.v0.f0;
    }
    else {
        v7 = (v5).u.v1.f0;
        v8 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v7 } } };
        return v8;
    }
    v9 = v6;
    v11 = (v9) <= UINT64_C(256) ? (v9) : UINT64_C(256);
    v10 = (UINT64_C(0)) <= v11 ? (UINT64_C(0)) : v11;
    v12 = mk_fn11(&(((mk_slice_uint8_t){ .data = (v3.data) + (v10), .len = (v11) - (v10) })), &((*v1)), &((*v2)));
    v13 = v12;
    return v13;
}
static mk_e5 mk_fn17(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a256_uint8_t v2;
    MK_UNUSED_LOCAL mk_e0 v6;
    MK_UNUSED_LOCAL mk_e5 v3, v4, v7, v11, v12;
    MK_UNUSED_LOCAL uint64_t v5, v8, v9, v10;
    for (size_t i = 0; i < 256; ++i) {
        v2.data[i] = UINT64_C(0);
    }
    v3 = mk_fn6(&((*v0)), &(mk_slice_uint8_t){ .data = (uint8_t *)mk_const9.data, .len = UINT64_C(10) }, &(mk_slice_uint8_t){ .data = v2.data, .len = UINT64_C(256) });
    v4 = v3;
    if ((v4).tag == UINT32_C(0)) {
        v5 = (v4).u.v0.f0;
    }
    else {
        v6 = (v4).u.v1.f0;
        v7 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v6 } } };
        return v7;
    }
    v8 = v5;
    v10 = (v8) <= UINT64_C(256) ? (v8) : UINT64_C(256);
    v9 = (UINT64_C(0)) <= v10 ? (UINT64_C(0)) : v10;
    v11 = mk_fn12(&(((mk_slice_uint8_t){ .data = (v2.data) + (v9), .len = (v10) - (v9) })), &((*v1)));
    v12 = v11;
    return v12;
}
static mk_e5 mk_fn18(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    mk_slice_uint8_t view2 = *v2;
    v2 = &view2;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_a256_uint8_t v3;
    MK_UNUSED_LOCAL mk_e0 v7;
    MK_UNUSED_LOCAL mk_e5 v4, v5, v8, v12, v13;
    MK_UNUSED_LOCAL uint64_t v6, v9, v10, v11;
    for (size_t i = 0; i < 256; ++i) {
        v3.data[i] = UINT64_C(0);
    }
    v4 = mk_fn6(&((*v0)), &(mk_slice_uint8_t){ .data = (uint8_t *)mk_const10.data, .len = UINT64_C(11) }, &(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(256) });
    v5 = v4;
    if ((v5).tag == UINT32_C(0)) {
        v6 = (v5).u.v0.f0;
    }
    else {
        v7 = (v5).u.v1.f0;
        v8 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v7 } } };
        return v8;
    }
    v9 = v6;
    v11 = (v9) <= UINT64_C(256) ? (v9) : UINT64_C(256);
    v10 = (UINT64_C(0)) <= v11 ? (UINT64_C(0)) : v11;
    v12 = mk_fn13(&(((mk_slice_uint8_t){ .data = (v3.data) + (v10), .len = (v11) - (v10) })), &((*v1)), &((*v2)));
    v13 = v12;
    return v13;
}
static mk_e5 mk_fn19(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    mk_slice_uint8_t view2 = *v2;
    v2 = &view2;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_a256_uint8_t v3;
    MK_UNUSED_LOCAL mk_e0 v7;
    MK_UNUSED_LOCAL mk_e5 v4, v5, v8, v12, v13;
    MK_UNUSED_LOCAL uint64_t v6, v9, v10, v11;
    for (size_t i = 0; i < 256; ++i) {
        v3.data[i] = UINT64_C(0);
    }
    v4 = mk_fn6(&((*v0)), &(mk_slice_uint8_t){ .data = (uint8_t *)mk_const11.data, .len = UINT64_C(14) }, &(mk_slice_uint8_t){ .data = v3.data, .len = UINT64_C(256) });
    v5 = v4;
    if ((v5).tag == UINT32_C(0)) {
        v6 = (v5).u.v0.f0;
    }
    else {
        v7 = (v5).u.v1.f0;
        v8 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v7 } } };
        return v8;
    }
    v9 = v6;
    v11 = (v9) <= UINT64_C(256) ? (v9) : UINT64_C(256);
    v10 = (UINT64_C(0)) <= v11 ? (UINT64_C(0)) : v11;
    v12 = mk_fn14(&(((mk_slice_uint8_t){ .data = (v3.data) + (v10), .len = (v11) - (v10) })), &((*v1)), &((*v2)));
    v13 = v12;
    return v13;
}
static uint8_t mk_fn20(uint8_t v0) {
    (void)&v0;
    uint8_t v1;
    (void)&v1;
    uint8_t v2;
    (void)&v2;
    uint8_t v3;
    (void)&v3;
    uint8_t v4;
    (void)&v4;
    uint8_t v5;
    (void)&v5;
    v1 = ((uint64_t)(v0) >= (uint64_t)(UINT64_C(33)));
    if (v1) {
        v3 = ((uint64_t)(v0) <= (uint64_t)(UINT64_C(126)));
        v2 = v3;
    }
    else {
        v2 = 0;
    }
    if (v2) {
        v5 = !(((v0) == (UINT64_C(45))));
        v4 = v5;
    }
    else {
        v4 = 0;
    }
    return v4;
}
static uint8_t mk_fn21(mk_slice_uint8_t *v0) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    MK_UNUSED_LOCAL uint64_t v1, v4, v6, v11, v12, v13, v17, v18, v20, v24, v28, v31, v32, v36, v37;
    MK_UNUSED_LOCAL uint8_t v2, v3, v5, v7, v8, v9, v10, v14, v15, v16, v19, v21, v22, v23, v25, v26;
    MK_UNUSED_LOCAL uint8_t v27, v29, v30, v33, v34, v35;
    v1 = ((*v0)).len;
    v2 = ((uint64_t)(v1) < (uint64_t)(UINT64_C(1)));
    if (v2) {
        v3 = 1;
    }
    else {
        v4 = ((*v0)).len;
        v5 = ((uint64_t)(v4) > (uint64_t)(UINT64_C(64)));
        v3 = v5;
    }
    if (v3) {
        return 0;
    }
    v6 = ((UINT64_C(0)) < ((*v0)).len ? (UINT64_C(0)) : (UINT64_C(0)) % (((*v0)).len + (((*v0)).len == 0)));
    v7 = (*v0).data[v6];
    v8 = mk_fn20(v7);
    v9 = !(v8);
    if (v9) {
        v10 = 1;
    }
    else {
        v11 = ((*v0)).len;
        v12 = mk_i_narrow((uint64_t)(v11) - (uint64_t)(UINT64_C(1)), 64);
        v13 = ((v12) < ((*v0)).len ? (v12) : (v12) % (((*v0)).len + (((*v0)).len == 0)));
        v14 = (*v0).data[v13];
        v15 = mk_fn20(v14);
        v16 = !(v15);
        v10 = v16;
    }
    if (v10) {
        return 0;
    }
    v17 = UINT64_C(1);
    for (;;) {
        v18 = ((*v0)).len;
        v19 = ((uint64_t)(v17) < (uint64_t)(v18));
        if (!(v19)) break;
        v20 = ((v17) < ((*v0)).len ? (v17) : (v17) % (((*v0)).len + (((*v0)).len == 0)));
        v21 = (*v0).data[v20];
        v22 = mk_fn20(v21);
        v23 = !(v22);
        if (v23) {
            v24 = ((v17) < ((*v0)).len ? (v17) : (v17) % (((*v0)).len + (((*v0)).len == 0)));
            v25 = (*v0).data[v24];
            v26 = !(((v25) == (UINT64_C(45))));
            if (v26) {
                v28 = ((v17) < ((*v0)).len ? (v17) : (v17) % (((*v0)).len + (((*v0)).len == 0)));
                v29 = (*v0).data[v28];
                v30 = !(((v29) == (UINT64_C(32))));
                v27 = v30;
            }
            else {
                v27 = 0;
            }
            if (v27) {
                return 0;
            }
            v31 = mk_i_narrow((uint64_t)(v17) - (uint64_t)(UINT64_C(1)), 64);
            v32 = ((v31) < ((*v0)).len ? (v31) : (v31) % (((*v0)).len + (((*v0)).len == 0)));
            v33 = (*v0).data[v32];
            v34 = mk_fn20(v33);
            v35 = !(v34);
            if (v35) {
                return 0;
            }
        }
        v36 = v17;
        v37 = mk_i_narrow((uint64_t)(v36) + (uint64_t)(UINT64_C(1)), 64);
        v17 = v37;
    }
    return 1;
}
static uint8_t mk_fn22(mk_slice_uint8_t *v0, uint64_t v1, mk_slice_uint8_t *v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view2 = *v2;
    v2 = &view2;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL uint64_t v3, v6, v7, v8, v10, v11, v13, v14, v16, v19, v20;
    MK_UNUSED_LOCAL uint8_t v4, v5, v9, v12, v15, v17, v18;
    v3 = ((*v0)).len;
    v4 = ((uint64_t)(v1) > (uint64_t)(v3));
    if (v4) {
        v5 = 1;
    }
    else {
        v6 = ((*v2)).len;
        v7 = ((*v0)).len;
        v8 = mk_i_narrow((uint64_t)(v7) - (uint64_t)(v1), 64);
        v9 = ((uint64_t)(v6) > (uint64_t)(v8));
        v5 = v9;
    }
    if (v5) {
        return 0;
    }
    v10 = UINT64_C(0);
    if ((v1 <= v0->len && v2->len <= v0->len - v1)) {
        for (;;) {
            v11 = ((*v2)).len;
            v12 = ((uint64_t)(v10) < (uint64_t)(v11));
            if (!(v12)) break;
            v13 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(v10), 64);
            v14 = v13;
            v15 = (*v0).data[v14];
            v16 = v10;
            v17 = (*v2).data[v16];
            v18 = !(((v15) == (v17)));
            if (v18) {
                return 0;
            }
            v19 = v10;
            v20 = mk_i_narrow((uint64_t)(v19) + (uint64_t)(UINT64_C(1)), 64);
            v10 = v20;
        }
    }
    else {
        for (;;) {
            v11 = ((*v2)).len;
            v12 = ((uint64_t)(v10) < (uint64_t)(v11));
            if (!(v12)) break;
            v13 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(v10), 64);
            v14 = ((v13) < ((*v0)).len ? (v13) : (v13) % (((*v0)).len + (((*v0)).len == 0)));
            v15 = (*v0).data[v14];
            v16 = ((v10) < ((*v2)).len ? (v10) : (v10) % (((*v2)).len + (((*v2)).len == 0)));
            v17 = (*v2).data[v16];
            v18 = !(((v15) == (v17)));
            if (v18) {
                return 0;
            }
            v19 = v10;
            v20 = mk_i_narrow((uint64_t)(v19) + (uint64_t)(UINT64_C(1)), 64);
            v10 = v20;
        }
    }
    return 1;
}
static uint8_t mk_fn23(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL uint64_t v2, v3, v5, v6, v8, v10, v13, v14;
    MK_UNUSED_LOCAL uint8_t v4, v7, v9, v11, v12;
    v2 = ((*v1)).len;
    v3 = ((*v0)).len;
    v4 = ((uint64_t)(v2) > (uint64_t)(v3));
    if (v4) {
        return 0;
    }
    v5 = UINT64_C(0);
    if (v1->len <= v0->len) {
        for (;;) {
            v6 = ((*v1)).len;
            v7 = ((uint64_t)(v5) < (uint64_t)(v6));
            if (!(v7)) break;
            v8 = v5;
            v9 = (*v0).data[v8];
            v10 = v5;
            v11 = (*v1).data[v10];
            v12 = !(((v9) == (v11)));
            if (v12) {
                return 0;
            }
            v13 = v5;
            v14 = mk_i_narrow((uint64_t)(v13) + (uint64_t)(UINT64_C(1)), 64);
            v5 = v14;
        }
    }
    else {
        for (;;) {
            v6 = ((*v1)).len;
            v7 = ((uint64_t)(v5) < (uint64_t)(v6));
            if (!(v7)) break;
            v8 = ((v5) < ((*v0)).len ? (v5) : (v5) % (((*v0)).len + (((*v0)).len == 0)));
            v9 = (*v0).data[v8];
            v10 = ((v5) < ((*v1)).len ? (v5) : (v5) % (((*v1)).len + (((*v1)).len == 0)));
            v11 = (*v1).data[v10];
            v12 = !(((v9) == (v11)));
            if (v12) {
                return 0;
            }
            v13 = v5;
            v14 = mk_i_narrow((uint64_t)(v13) + (uint64_t)(UINT64_C(1)), 64);
            v5 = v14;
        }
    }
    return 1;
}
static mk_unit mk_fn24(mk_slice_uint8_t *v0, uint64_t v1, mk_slice_uint8_t *v2, uint64_t v3) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view2 = *v2;
    v2 = &view2;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    (void)&v3;
    MK_UNUSED_LOCAL uint64_t v4, v6, v7, v8, v10, v11;
    MK_UNUSED_LOCAL uint8_t v5, v9;
    v4 = UINT64_C(0);
    if ((v1 <= v0->len && v3 <= v0->len - v1) && v3 <= v2->len) {
        for (;;) {
            v5 = ((uint64_t)(v4) < (uint64_t)(v3));
            if (!(v5)) break;
            v6 = v4;
            v7 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(v4), 64);
            v8 = v7;
            v9 = (*v0).data[v8];
            (*v2).data[v6] = v9;
            v10 = v4;
            v11 = mk_i_narrow((uint64_t)(v10) + (uint64_t)(UINT64_C(1)), 64);
            v4 = v11;
        }
    }
    else {
        for (;;) {
            v5 = ((uint64_t)(v4) < (uint64_t)(v3));
            if (!(v5)) break;
            v6 = ((v4) < ((*v2)).len ? (v4) : (v4) % (((*v2)).len + (((*v2)).len == 0)));
            v7 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(v4), 64);
            v8 = ((v7) < ((*v0)).len ? (v7) : (v7) % (((*v0)).len + (((*v0)).len == 0)));
            v9 = (*v0).data[v8];
            (*v2).data[v6] = v9;
            v10 = v4;
            v11 = mk_i_narrow((uint64_t)(v10) + (uint64_t)(UINT64_C(1)), 64);
            v4 = v11;
        }
    }
    return (mk_unit){0};
}
__attribute__((noinline,used)) uint64_t mk_fn25(uint8_t v0) {
    (void)&v0;
    MK_UNUSED_LOCAL uint64_t v5, v10, v16;
    MK_UNUSED_LOCAL uint8_t v1, v2, v3, v4, v6, v7, v8, v9, v11, v12, v13, v14, v15, v17, v18;
    v1 = ((uint64_t)(v0) >= (uint64_t)(UINT64_C(65)));
    if (v1) {
        v3 = ((uint64_t)(v0) <= (uint64_t)(UINT64_C(90)));
        v2 = v3;
    }
    else {
        v2 = 0;
    }
    if (v2) {
        v4 = mk_i_narrow((uint64_t)(v0) - (uint64_t)(UINT64_C(65)), 8);
        v5 = mk_i_narrow((uint64_t)(v4), 64);
        return v5;
    }
    v6 = ((uint64_t)(v0) >= (uint64_t)(UINT64_C(97)));
    if (v6) {
        v8 = ((uint64_t)(v0) <= (uint64_t)(UINT64_C(122)));
        v7 = v8;
    }
    else {
        v7 = 0;
    }
    if (v7) {
        v9 = mk_i_narrow((uint64_t)(v0) - (uint64_t)(UINT64_C(71)), 8);
        v10 = mk_i_narrow((uint64_t)(v9), 64);
        return v10;
    }
    v11 = ((uint64_t)(v0) >= (uint64_t)(UINT64_C(48)));
    if (v11) {
        v13 = ((uint64_t)(v0) <= (uint64_t)(UINT64_C(57)));
        v12 = v13;
    }
    else {
        v12 = 0;
    }
    if (v12) {
        v14 = mk_i_narrow((uint64_t)(v0) - (uint64_t)(UINT64_C(48)), 8);
        v15 = mk_i_narrow((uint64_t)(v14) + (uint64_t)(UINT64_C(52)), 8);
        v16 = mk_i_narrow((uint64_t)(v15), 64);
        return v16;
    }
    v17 = ((v0) == (UINT64_C(43)));
    if (v17) {
        return UINT64_C(62);
    }
    v18 = ((v0) == (UINT64_C(47)));
    if (v18) {
        return UINT64_C(63);
    }
    return UINT64_C(64);
}
static uint8_t mk_fn26(uint64_t v0) {
    (void)&v0;
    MK_UNUSED_LOCAL uint64_t v2, v5, v8;
    MK_UNUSED_LOCAL uint8_t v1, v3, v4, v6, v7, v9, v10;
    v1 = ((uint64_t)(v0) < (uint64_t)(UINT64_C(26)));
    if (v1) {
        v2 = mk_i_narrow((uint64_t)(v0) + (uint64_t)(UINT64_C(65)), 64);
        v3 = mk_i_narrow((uint64_t)(v2), 8);
        return v3;
    }
    v4 = ((uint64_t)(v0) < (uint64_t)(UINT64_C(52)));
    if (v4) {
        v5 = mk_i_narrow((uint64_t)(v0) + (uint64_t)(UINT64_C(71)), 64);
        v6 = mk_i_narrow((uint64_t)(v5), 8);
        return v6;
    }
    v7 = ((uint64_t)(v0) < (uint64_t)(UINT64_C(62)));
    if (v7) {
        v8 = mk_i_narrow((uint64_t)(v0) - (uint64_t)(UINT64_C(4)), 64);
        v9 = mk_i_narrow((uint64_t)(v8), 8);
        return v9;
    }
    v10 = ((v0) == (UINT64_C(62)));
    if (v10) {
        return UINT64_C(43);
    }
    return UINT64_C(47);
}
static uint64_t mk_fn27(mk_slice_uint8_t *v0, uint64_t v1, uint64_t v2, uint64_t v3) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    (void)&v3;
    MK_UNUSED_LOCAL uint64_t v4, v5, v6, v8, v9, v10, v11, v13;
    MK_UNUSED_LOCAL uint8_t v7, v12;
    v4 = mk_i_narrow((uint64_t)(v2) - (uint64_t)(v1), 64);
    v5 = mk_i_narrow((uint64_t)(v4) - (uint64_t)(v3), 64);
    v6 = mk_i_udivrem(v3, UINT64_C(64), 0);
    v7 = ((uint64_t)(v6) >= (uint64_t)(v5));
    if (v7) {
        return UINT64_C(0);
    }
    v8 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(v3), 64);
    v9 = mk_i_udivrem(v3, UINT64_C(64), 0);
    v10 = mk_i_narrow((uint64_t)(v8) + (uint64_t)(v9), 64);
    v11 = ((v10) < ((*v0)).len ? (v10) : (v10) % (((*v0)).len + (((*v0)).len == 0)));
    v12 = (*v0).data[v11];
    v13 = mk_fn25(v12);
    return v13;
}
static mk_s2 mk_fn28(mk_slice_uint8_t *v0, uint64_t v1, uint64_t v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_e0 v10, v22, v28, v31, v35, v40, v45, v47, v59, v67, v75, v77;
    MK_UNUSED_LOCAL mk_s2 v11, v23, v29, v32, v36, v41, v46, v48, v60, v68, v76, v78;
    MK_UNUSED_LOCAL uint64_t v3, v6, v7, v12, v13, v14, v15, v17, v18, v24, v37, v38, v42, v49, v50, v51;
    MK_UNUSED_LOCAL uint64_t v52, v53, v54, v55, v63, v64, v65, v71, v72, v73;
    MK_UNUSED_LOCAL uint8_t v4, v5, v8, v9, v16, v19, v20, v21, v25, v26, v27, v30, v33, v34, v39, v43;
    MK_UNUSED_LOCAL uint8_t v44, v56, v57, v58, v61, v62, v66, v69, v70, v74;
    v3 = mk_i_narrow((uint64_t)(v2) - (uint64_t)(v1), 64);
    v4 = ((uint64_t)(v3) < (uint64_t)(UINT64_C(5)));
    if (v4) {
        v5 = 1;
    }
    else {
        v6 = mk_i_narrow((uint64_t)(v2) - (uint64_t)(UINT64_C(1)), 64);
        v7 = ((v6) < ((*v0)).len ? (v6) : (v6) % (((*v0)).len + (((*v0)).len == 0)));
        v8 = (*v0).data[v7];
        v9 = !(((v8) == (UINT64_C(10))));
        v5 = v9;
    }
    if (v5) {
        v10 = (mk_e0){ .tag = UINT32_C(2) };
        v11 = (mk_s2){ 0, v10, UINT64_C(0), UINT64_C(0) };
        return v11;
    }
    v12 = UINT64_C(0);
    v13 = UINT64_C(0);
    v14 = UINT64_C(0);
    v15 = UINT64_C(0);
    for (;;) {
        v16 = ((uint64_t)(v12) < (uint64_t)(v3));
        if (!(v16)) break;
        v17 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(v12), 64);
        v18 = ((v17) < ((*v0)).len ? (v17) : (v17) % (((*v0)).len + (((*v0)).len == 0)));
        v19 = (*v0).data[v18];
        v20 = ((v19) == (UINT64_C(10)));
        if (v20) {
            v21 = ((v14) == (UINT64_C(0)));
            if (v21) {
                v22 = (mk_e0){ .tag = UINT32_C(2) };
                v23 = (mk_s2){ 0, v22, UINT64_C(0), UINT64_C(0) };
                return v23;
            }
            v24 = mk_i_narrow((uint64_t)(v12) + (uint64_t)(UINT64_C(1)), 64);
            v25 = !(((v24) == (v3)));
            if (v25) {
                v27 = !(((v14) == (UINT64_C(64))));
                v26 = v27;
            }
            else {
                v26 = 0;
            }
            if (v26) {
                v28 = (mk_e0){ .tag = UINT32_C(2) };
                v29 = (mk_s2){ 0, v28, UINT64_C(0), UINT64_C(0) };
                return v29;
            }
            v14 = UINT64_C(0);
        }
        else {
            v30 = ((v14) == (UINT64_C(64)));
            if (v30) {
                v31 = (mk_e0){ .tag = UINT32_C(2) };
                v32 = (mk_s2){ 0, v31, UINT64_C(0), UINT64_C(0) };
                return v32;
            }
            v33 = ((v19) == (UINT64_C(61)));
            if (v33) {
                v34 = ((v15) == (UINT64_C(2)));
                if (v34) {
                    v35 = (mk_e0){ .tag = UINT32_C(3) };
                    v36 = (mk_s2){ 0, v35, UINT64_C(0), UINT64_C(0) };
                    return v36;
                }
                v37 = v15;
                v38 = mk_i_narrow((uint64_t)(v37) + (uint64_t)(UINT64_C(1)), 64);
                v15 = v38;
            }
            else {
                v39 = ((uint64_t)(v15) > (uint64_t)(UINT64_C(0)));
                if (v39) {
                    v40 = (mk_e0){ .tag = UINT32_C(3) };
                    v41 = (mk_s2){ 0, v40, UINT64_C(0), UINT64_C(0) };
                    return v41;
                }
                v42 = mk_fn25(v19);
                v43 = ((v42) == (UINT64_C(64)));
                if (v43) {
                    v44 = ((v19) == (UINT64_C(13)));
                    if (v44) {
                        v45 = (mk_e0){ .tag = UINT32_C(2) };
                        v46 = (mk_s2){ 0, v45, UINT64_C(0), UINT64_C(0) };
                        return v46;
                    }
                    v47 = (mk_e0){ .tag = UINT32_C(3) };
                    v48 = (mk_s2){ 0, v47, UINT64_C(0), UINT64_C(0) };
                    return v48;
                }
            }
            v49 = v13;
            v50 = mk_i_narrow((uint64_t)(v49) + (uint64_t)(UINT64_C(1)), 64);
            v13 = v50;
            v51 = v14;
            v52 = mk_i_narrow((uint64_t)(v51) + (uint64_t)(UINT64_C(1)), 64);
            v14 = v52;
        }
        v53 = v12;
        v54 = mk_i_narrow((uint64_t)(v53) + (uint64_t)(UINT64_C(1)), 64);
        v12 = v54;
    }
    v55 = mk_i_udivrem(v13, UINT64_C(4), 1);
    v56 = !(((v55) == (UINT64_C(0))));
    if (v56) {
        v57 = 1;
    }
    else {
        v58 = ((uint64_t)(v13) < (uint64_t)(UINT64_C(4)));
        v57 = v58;
    }
    if (v57) {
        v59 = (mk_e0){ .tag = UINT32_C(3) };
        v60 = (mk_s2){ 0, v59, UINT64_C(0), UINT64_C(0) };
        return v60;
    }
    v61 = ((v15) == (UINT64_C(1)));
    if (v61) {
        v63 = mk_i_narrow((uint64_t)(v13) - (uint64_t)(UINT64_C(2)), 64);
        v64 = mk_fn27(&((*v0)), v1, v2, v63);
        v65 = mk_i_udivrem(v64, UINT64_C(4), 1);
        v66 = !(((v65) == (UINT64_C(0))));
        v62 = v66;
    }
    else {
        v62 = 0;
    }
    if (v62) {
        v67 = (mk_e0){ .tag = UINT32_C(4) };
        v68 = (mk_s2){ 0, v67, UINT64_C(0), UINT64_C(0) };
        return v68;
    }
    v69 = ((v15) == (UINT64_C(2)));
    if (v69) {
        v71 = mk_i_narrow((uint64_t)(v13) - (uint64_t)(UINT64_C(3)), 64);
        v72 = mk_fn27(&((*v0)), v1, v2, v71);
        v73 = mk_i_udivrem(v72, UINT64_C(16), 1);
        v74 = !(((v73) == (UINT64_C(0))));
        v70 = v74;
    }
    else {
        v70 = 0;
    }
    if (v70) {
        v75 = (mk_e0){ .tag = UINT32_C(4) };
        v76 = (mk_s2){ 0, v75, UINT64_C(0), UINT64_C(0) };
        return v76;
    }
    v77 = (mk_e0){ .tag = UINT32_C(2) };
    v78 = (mk_s2){ 1, v77, v13, v15 };
    return v78;
}
static mk_unit mk_fn29(mk_slice_uint8_t *v0, uint64_t v1, uint64_t v2, uint64_t v3, mk_slice_uint8_t *v4, uint64_t v5) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view4 = *v4;
    v4 = &view4;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    (void)&v3;
    (void)&v4;
    (void)&v5;
    MK_UNUSED_LOCAL uint64_t v6, v7, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22;
    MK_UNUSED_LOCAL uint64_t v23, v24, v26, v27, v28, v29, v30, v32, v33, v35, v36, v37, v38, v39, v40, v41;
    MK_UNUSED_LOCAL uint64_t v43, v44, v46, v47, v48, v49, v50, v51, v53, v54;
    MK_UNUSED_LOCAL uint8_t v8, v25, v31, v34, v42, v45, v52;
    v6 = mk_i_udivrem(v3, UINT64_C(4), 0);
    v7 = UINT64_C(0);
    for (;;) {
        v8 = ((uint64_t)(v7) < (uint64_t)(v6));
        if (!(v8)) break;
        v9 = mk_i_narrow((uint64_t)(UINT64_C(4)) * (uint64_t)(v7), 64);
        v10 = mk_fn27(&((*v0)), v1, v2, v9);
        v11 = mk_i_udivrem(v10, UINT64_C(64), 1);
        v12 = mk_i_narrow((uint64_t)(UINT64_C(4)) * (uint64_t)(v7), 64);
        v13 = mk_i_narrow((uint64_t)(v12) + (uint64_t)(UINT64_C(1)), 64);
        v14 = mk_fn27(&((*v0)), v1, v2, v13);
        v15 = mk_i_udivrem(v14, UINT64_C(64), 1);
        v16 = mk_i_narrow((uint64_t)(UINT64_C(4)) * (uint64_t)(v7), 64);
        v17 = mk_i_narrow((uint64_t)(v16) + (uint64_t)(UINT64_C(2)), 64);
        v18 = mk_fn27(&((*v0)), v1, v2, v17);
        v19 = mk_i_udivrem(v18, UINT64_C(64), 1);
        v20 = mk_i_narrow((uint64_t)(UINT64_C(4)) * (uint64_t)(v7), 64);
        v21 = mk_i_narrow((uint64_t)(v20) + (uint64_t)(UINT64_C(3)), 64);
        v22 = mk_fn27(&((*v0)), v1, v2, v21);
        v23 = mk_i_udivrem(v22, UINT64_C(64), 1);
        v24 = mk_i_narrow((uint64_t)(UINT64_C(3)) * (uint64_t)(v7), 64);
        v25 = ((uint64_t)(v24) < (uint64_t)(v5));
        if (v25) {
            v26 = mk_i_narrow((uint64_t)(UINT64_C(3)) * (uint64_t)(v7), 64);
            v27 = ((v26) < ((*v4)).len ? (v26) : (v26) % (((*v4)).len + (((*v4)).len == 0)));
            v28 = mk_i_narrow((uint64_t)(v11) * (uint64_t)(UINT64_C(4)), 64);
            v29 = mk_i_udivrem(v15, UINT64_C(16), 0);
            v30 = mk_i_narrow((uint64_t)(v28) + (uint64_t)(v29), 64);
            v31 = mk_i_narrow((uint64_t)(v30), 8);
            (*v4).data[v27] = v31;
        }
        v32 = mk_i_narrow((uint64_t)(UINT64_C(3)) * (uint64_t)(v7), 64);
        v33 = mk_i_narrow((uint64_t)(v32) + (uint64_t)(UINT64_C(1)), 64);
        v34 = ((uint64_t)(v33) < (uint64_t)(v5));
        if (v34) {
            v35 = mk_i_narrow((uint64_t)(UINT64_C(3)) * (uint64_t)(v7), 64);
            v36 = mk_i_narrow((uint64_t)(v35) + (uint64_t)(UINT64_C(1)), 64);
            v37 = ((v36) < ((*v4)).len ? (v36) : (v36) % (((*v4)).len + (((*v4)).len == 0)));
            v38 = mk_i_udivrem(v15, UINT64_C(16), 1);
            v39 = mk_i_narrow((uint64_t)(v38) * (uint64_t)(UINT64_C(16)), 64);
            v40 = mk_i_udivrem(v19, UINT64_C(4), 0);
            v41 = mk_i_narrow((uint64_t)(v39) + (uint64_t)(v40), 64);
            v42 = mk_i_narrow((uint64_t)(v41), 8);
            (*v4).data[v37] = v42;
        }
        v43 = mk_i_narrow((uint64_t)(UINT64_C(3)) * (uint64_t)(v7), 64);
        v44 = mk_i_narrow((uint64_t)(v43) + (uint64_t)(UINT64_C(2)), 64);
        v45 = ((uint64_t)(v44) < (uint64_t)(v5));
        if (v45) {
            v46 = mk_i_narrow((uint64_t)(UINT64_C(3)) * (uint64_t)(v7), 64);
            v47 = mk_i_narrow((uint64_t)(v46) + (uint64_t)(UINT64_C(2)), 64);
            v48 = ((v47) < ((*v4)).len ? (v47) : (v47) % (((*v4)).len + (((*v4)).len == 0)));
            v49 = mk_i_udivrem(v19, UINT64_C(4), 1);
            v50 = mk_i_narrow((uint64_t)(v49) * (uint64_t)(UINT64_C(64)), 64);
            v51 = mk_i_narrow((uint64_t)(v50) + (uint64_t)(v23), 64);
            v52 = mk_i_narrow((uint64_t)(v51), 8);
            (*v4).data[v48] = v52;
        }
        v53 = v7;
        v54 = mk_i_narrow((uint64_t)(v53) + (uint64_t)(UINT64_C(1)), 64);
        v7 = v54;
    }
    return (mk_unit){0};
}
static mk_s4 mk_fn30(mk_e0 v0) {
    (void)&v0;
    mk_s4 v1;
    (void)&v1;
    v1 = (mk_s4){ 0, v0, UINT64_C(0) };
    return v1;
}
static mk_s4 mk_fn31(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    mk_slice_uint8_t view2 = *v2;
    v2 = &view2;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_e0 v5, v12, v16, v20, v25, v31, v38, v43, v49, v56, v63, v72, v76;
    MK_UNUSED_LOCAL mk_s2 v59, v60;
    MK_UNUSED_LOCAL mk_s4 v6, v13, v17, v21, v26, v32, v39, v44, v50, v57, v64, v73, v77;
    MK_UNUSED_LOCAL uint64_t v7, v8, v9, v10, v22, v27, v28, v33, v34, v35, v40, v45, v46, v51, v52, v53;
    MK_UNUSED_LOCAL uint64_t v58, v65, v66, v67, v68, v69, v70, v74, v75;
    MK_UNUSED_LOCAL uint8_t v3, v4, v11, v14, v15, v18, v19, v23, v24, v29, v30, v36, v37, v41, v42, v47;
    MK_UNUSED_LOCAL uint8_t v48, v54, v55, v61, v62, v71;
    v3 = mk_fn21(&((*v1)));
    v4 = !(v3);
    if (v4) {
        v5 = (mk_e0){ .tag = UINT32_C(1) };
        v6 = mk_fn30(v5);
        return v6;
    }
    v7 = ((*v1)).len;
    v8 = ((*v0)).len;
    v9 = mk_i_narrow((uint64_t)(UINT64_C(2)) * (uint64_t)(v7), 64);
    v10 = mk_i_narrow((uint64_t)(UINT64_C(37)) + (uint64_t)(v9), 64);
    v11 = ((uint64_t)(v8) < (uint64_t)(v10));
    if (v11) {
        v12 = (mk_e0){ .tag = UINT32_C(0) };
        v13 = mk_fn30(v12);
        return v13;
    }
    v14 = mk_fn22(&((*v0)), UINT64_C(0), &(mk_slice_uint8_t){ .data = (uint8_t *)mk_const12.data, .len = UINT64_C(11) });
    v15 = !(v14);
    if (v15) {
        v16 = (mk_e0){ .tag = UINT32_C(0) };
        v17 = mk_fn30(v16);
        return v17;
    }
    v18 = mk_fn22(&((*v0)), UINT64_C(11), &((*v1)));
    v19 = !(v18);
    if (v19) {
        v20 = (mk_e0){ .tag = UINT32_C(1) };
        v21 = mk_fn30(v20);
        return v21;
    }
    v22 = mk_i_narrow((uint64_t)(UINT64_C(11)) + (uint64_t)(v7), 64);
    v23 = mk_fn22(&((*v0)), v22, &(mk_slice_uint8_t){ .data = (uint8_t *)mk_const14.data, .len = UINT64_C(5) });
    v24 = !(v23);
    if (v24) {
        v25 = (mk_e0){ .tag = UINT32_C(0) };
        v26 = mk_fn30(v25);
        return v26;
    }
    v27 = mk_i_narrow((uint64_t)(UINT64_C(16)) + (uint64_t)(v7), 64);
    v28 = ((v27) < ((*v0)).len ? (v27) : (v27) % (((*v0)).len + (((*v0)).len == 0)));
    v29 = (*v0).data[v28];
    v30 = !(((v29) == (UINT64_C(10))));
    if (v30) {
        v31 = (mk_e0){ .tag = UINT32_C(0) };
        v32 = mk_fn30(v31);
        return v32;
    }
    v33 = ((*v0)).len;
    v34 = mk_i_narrow((uint64_t)(UINT64_C(15)) + (uint64_t)(v7), 64);
    v35 = mk_i_narrow((uint64_t)(v33) - (uint64_t)(v34), 64);
    v36 = mk_fn22(&((*v0)), v35, &(mk_slice_uint8_t){ .data = (uint8_t *)mk_const13.data, .len = UINT64_C(9) });
    v37 = !(v36);
    if (v37) {
        v38 = (mk_e0){ .tag = UINT32_C(0) };
        v39 = mk_fn30(v38);
        return v39;
    }
    v40 = mk_i_narrow((uint64_t)(v35) + (uint64_t)(UINT64_C(9)), 64);
    v41 = mk_fn22(&((*v0)), v40, &((*v1)));
    v42 = !(v41);
    if (v42) {
        v43 = (mk_e0){ .tag = UINT32_C(1) };
        v44 = mk_fn30(v43);
        return v44;
    }
    v45 = mk_i_narrow((uint64_t)(v35) + (uint64_t)(UINT64_C(9)), 64);
    v46 = mk_i_narrow((uint64_t)(v45) + (uint64_t)(v7), 64);
    v47 = mk_fn22(&((*v0)), v46, &(mk_slice_uint8_t){ .data = (uint8_t *)mk_const14.data, .len = UINT64_C(5) });
    v48 = !(v47);
    if (v48) {
        v49 = (mk_e0){ .tag = UINT32_C(0) };
        v50 = mk_fn30(v49);
        return v50;
    }
    v51 = ((*v0)).len;
    v52 = mk_i_narrow((uint64_t)(v51) - (uint64_t)(UINT64_C(1)), 64);
    v53 = ((v52) < ((*v0)).len ? (v52) : (v52) % (((*v0)).len + (((*v0)).len == 0)));
    v54 = (*v0).data[v53];
    v55 = !(((v54) == (UINT64_C(10))));
    if (v55) {
        v56 = (mk_e0){ .tag = UINT32_C(0) };
        v57 = mk_fn30(v56);
        return v57;
    }
    v58 = mk_i_narrow((uint64_t)(UINT64_C(17)) + (uint64_t)(v7), 64);
    v59 = mk_fn28(&((*v0)), v58, v35);
    v60 = v59;
    v61 = v60.f0;
    v62 = !(v61);
    if (v62) {
        v63 = v60.f1;
        v64 = mk_fn30(v63);
        return v64;
    }
    v65 = v60.f2;
    v66 = mk_i_udivrem(v65, UINT64_C(4), 0);
    v67 = mk_i_narrow((uint64_t)(v66) * (uint64_t)(UINT64_C(3)), 64);
    v68 = v60.f3;
    v69 = mk_i_narrow((uint64_t)(v67) - (uint64_t)(v68), 64);
    v70 = ((*v2)).len;
    v71 = ((uint64_t)(v69) > (uint64_t)(v70));
    if (v71) {
        v72 = (mk_e0){ .tag = UINT32_C(5) };
        v73 = mk_fn30(v72);
        return v73;
    }
    v74 = mk_i_narrow((uint64_t)(UINT64_C(17)) + (uint64_t)(v7), 64);
    v75 = v60.f2;
    (void)mk_fn29(&((*v0)), v74, v35, v75, &((*v2)), v69);
    v76 = (mk_e0){ .tag = UINT32_C(2) };
    v77 = (mk_s4){ 1, v76, v69 };
    return v77;
}
static uint64_t mk_fn32(mk_slice_uint8_t *v0, uint64_t v1, uint64_t v2, uint8_t v3) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    (void)&v3;
    uint8_t v4;
    (void)&v4;
    uint64_t v5;
    (void)&v5;
    uint64_t v6;
    (void)&v6;
    v4 = ((uint64_t)(v1) < (uint64_t)(v2));
    if (v4) {
        v5 = ((v1) < ((*v0)).len ? (v1) : (v1) % (((*v0)).len + (((*v0)).len == 0)));
        (*v0).data[v5] = v3;
        v6 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(UINT64_C(1)), 64);
        return v6;
    }
    return v1;
}
static uint64_t mk_fn33(mk_slice_uint8_t *v0, uint64_t v1, uint64_t v2, mk_slice_uint8_t *v3) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view3 = *v3;
    v3 = &view3;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    (void)&v3;
    MK_UNUSED_LOCAL uint64_t v4, v5, v6, v8, v10, v11, v12;
    MK_UNUSED_LOCAL uint8_t v7, v9;
    v4 = v1;
    v5 = UINT64_C(0);
    for (;;) {
        v6 = ((*v3)).len;
        v7 = ((uint64_t)(v5) < (uint64_t)(v6));
        if (!(v7)) break;
        v8 = v5;
        v9 = (*v3).data[v8];
        v10 = mk_fn32(&((*v0)), v4, v2, v9);
        v4 = v10;
        v11 = v5;
        v12 = mk_i_narrow((uint64_t)(v11) + (uint64_t)(UINT64_C(1)), 64);
        v5 = v12;
    }
    return v4;
}
static uint64_t mk_fn34(mk_slice_uint8_t *v0, uint64_t v1, uint64_t v2, uint64_t v3, uint8_t v4) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    (void)&v3;
    (void)&v4;
    uint64_t v5;
    (void)&v5;
    uint64_t v6;
    (void)&v6;
    uint64_t v7;
    (void)&v7;
    uint8_t v8;
    (void)&v8;
    uint64_t v9;
    (void)&v9;
    v5 = mk_fn32(&((*v0)), v1, v2, v4);
    v6 = v5;
    v7 = mk_i_udivrem(v3, UINT64_C(64), 1);
    v8 = ((v7) == (UINT64_C(63)));
    if (v8) {
        v9 = mk_fn32(&((*v0)), v6, v2, UINT64_C(10));
        return v9;
    }
    return v6;
}
static uint64_t mk_fn35(mk_slice_uint8_t *v0, uint64_t v1, uint64_t v2, mk_slice_uint8_t *v3, uint64_t v4) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view3 = *v3;
    v3 = &view3;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    (void)&v3;
    (void)&v4;
    MK_UNUSED_LOCAL uint64_t v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v18, v19, v20, v21, v25;
    MK_UNUSED_LOCAL uint64_t v27, v28, v29, v30, v33, v35, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46;
    MK_UNUSED_LOCAL uint64_t v47, v48;
    MK_UNUSED_LOCAL uint8_t v16, v17, v22, v23, v24, v26, v31, v32, v34, v36;
    v5 = ((*v3)).len;
    v6 = mk_i_narrow((uint64_t)(UINT64_C(3)) * (uint64_t)(v4), 64);
    v7 = mk_fn36(&((*v3)), v6);
    v8 = v7;
    v9 = mk_i_narrow((uint64_t)(v6) + (uint64_t)(UINT64_C(1)), 64);
    v10 = mk_fn36(&((*v3)), v9);
    v11 = v10;
    v12 = mk_i_narrow((uint64_t)(v6) + (uint64_t)(UINT64_C(2)), 64);
    v13 = mk_fn36(&((*v3)), v12);
    v14 = v13;
    v15 = mk_i_udivrem(v8, UINT64_C(4), 0);
    v16 = mk_fn26(v15);
    v17 = v16;
    v18 = mk_i_udivrem(v8, UINT64_C(4), 1);
    v19 = mk_i_narrow((uint64_t)(v18) * (uint64_t)(UINT64_C(16)), 64);
    v20 = mk_i_udivrem(v11, UINT64_C(16), 0);
    v21 = mk_i_narrow((uint64_t)(v19) + (uint64_t)(v20), 64);
    v22 = mk_fn26(v21);
    v23 = v22;
    v24 = UINT64_C(61);
    v25 = mk_i_narrow((uint64_t)(v6) + (uint64_t)(UINT64_C(1)), 64);
    v26 = ((uint64_t)(v25) < (uint64_t)(v5));
    if (v26) {
        v27 = mk_i_udivrem(v11, UINT64_C(16), 1);
        v28 = mk_i_narrow((uint64_t)(v27) * (uint64_t)(UINT64_C(4)), 64);
        v29 = mk_i_udivrem(v14, UINT64_C(64), 0);
        v30 = mk_i_narrow((uint64_t)(v28) + (uint64_t)(v29), 64);
        v31 = mk_fn26(v30);
        v24 = v31;
    }
    v32 = UINT64_C(61);
    v33 = mk_i_narrow((uint64_t)(v6) + (uint64_t)(UINT64_C(2)), 64);
    v34 = ((uint64_t)(v33) < (uint64_t)(v5));
    if (v34) {
        v35 = mk_i_udivrem(v14, UINT64_C(64), 1);
        v36 = mk_fn26(v35);
        v32 = v36;
    }
    v37 = mk_i_narrow((uint64_t)(UINT64_C(4)) * (uint64_t)(v4), 64);
    v38 = mk_fn34(&((*v0)), v1, v2, v37, v17);
    v39 = v38;
    v40 = mk_i_narrow((uint64_t)(UINT64_C(4)) * (uint64_t)(v4), 64);
    v41 = mk_i_narrow((uint64_t)(v40) + (uint64_t)(UINT64_C(1)), 64);
    v42 = mk_fn34(&((*v0)), v39, v2, v41, v23);
    v39 = v42;
    v43 = mk_i_narrow((uint64_t)(UINT64_C(4)) * (uint64_t)(v4), 64);
    v44 = mk_i_narrow((uint64_t)(v43) + (uint64_t)(UINT64_C(2)), 64);
    v45 = mk_fn34(&((*v0)), v39, v2, v44, v24);
    v39 = v45;
    v46 = mk_i_narrow((uint64_t)(UINT64_C(4)) * (uint64_t)(v4), 64);
    v47 = mk_i_narrow((uint64_t)(v46) + (uint64_t)(UINT64_C(3)), 64);
    v48 = mk_fn34(&((*v0)), v39, v2, v47, v32);
    v39 = v48;
    return v39;
}
static uint64_t mk_fn36(mk_slice_uint8_t *v0, uint64_t v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    uint64_t v2;
    (void)&v2;
    uint8_t v3;
    (void)&v3;
    uint64_t v4;
    (void)&v4;
    uint8_t v5;
    (void)&v5;
    uint64_t v6;
    (void)&v6;
    v2 = ((*v0)).len;
    v3 = ((uint64_t)(v1) < (uint64_t)(v2));
    if (v3) {
        v4 = ((v1) < ((*v0)).len ? (v1) : (v1) % (((*v0)).len + (((*v0)).len == 0)));
        v5 = (*v0).data[v4];
        v6 = mk_i_narrow((uint64_t)(v5), 64);
        return v6;
    }
    return UINT64_C(0);
}
static mk_s4 mk_fn37(mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view1 = *v1;
    v1 = &view1;
    mk_slice_uint8_t view2 = *v2;
    v2 = &view2;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_e0 v5, v12, v20, v43;
    MK_UNUSED_LOCAL mk_s4 v6, v13, v21, v44;
    MK_UNUSED_LOCAL uint64_t v7, v10, v14, v15, v16, v17, v18, v22, v23, v24, v25, v26, v27, v28, v29, v30;
    MK_UNUSED_LOCAL uint64_t v32, v33, v34, v35, v36, v38, v39, v40, v41, v42;
    MK_UNUSED_LOCAL uint8_t v3, v4, v8, v9, v11, v19, v31, v37;
    v3 = mk_fn21(&((*v0)));
    v4 = !(v3);
    if (v4) {
        v5 = (mk_e0){ .tag = UINT32_C(1) };
        v6 = mk_fn30(v5);
        return v6;
    }
    v7 = ((*v1)).len;
    v8 = ((uint64_t)(v7) < (uint64_t)(UINT64_C(1)));
    if (v8) {
        v9 = 1;
    }
    else {
        v10 = ((*v1)).len;
        v11 = ((uint64_t)(v10) > (uint64_t)(UINT64_C(16777216)));
        v9 = v11;
    }
    if (v9) {
        v12 = (mk_e0){ .tag = UINT32_C(7) };
        v13 = mk_fn30(v12);
        return v13;
    }
    v14 = ((*v0)).len;
    v15 = ((*v1)).len;
    v16 = mk_fn7(v14, v15);
    v17 = v16;
    v18 = ((*v2)).len;
    v19 = ((uint64_t)(v17) > (uint64_t)(v18));
    if (v19) {
        v20 = (mk_e0){ .tag = UINT32_C(5) };
        v21 = mk_fn30(v20);
        return v21;
    }
    v22 = mk_fn33(&((*v2)), UINT64_C(0), v17, &(mk_slice_uint8_t){ .data = (uint8_t *)mk_const12.data, .len = UINT64_C(11) });
    v23 = v22;
    v24 = mk_fn33(&((*v2)), v23, v17, &((*v0)));
    v23 = v24;
    v25 = mk_fn33(&((*v2)), v23, v17, &(mk_slice_uint8_t){ .data = (uint8_t *)mk_const14.data, .len = UINT64_C(5) });
    v23 = v25;
    v26 = mk_fn32(&((*v2)), v23, v17, UINT64_C(10));
    v23 = v26;
    v27 = ((*v1)).len;
    v28 = mk_i_narrow((uint64_t)(v27) + (uint64_t)(UINT64_C(2)), 64);
    v29 = mk_i_udivrem(v28, UINT64_C(3), 0);
    v30 = UINT64_C(0);
    for (;;) {
        v31 = ((uint64_t)(v30) < (uint64_t)(v29));
        if (!(v31)) break;
        v32 = mk_fn35(&((*v2)), v23, v17, &((*v1)), v30);
        v23 = v32;
        v33 = v30;
        v34 = mk_i_narrow((uint64_t)(v33) + (uint64_t)(UINT64_C(1)), 64);
        v30 = v34;
    }
    v35 = mk_i_narrow((uint64_t)(UINT64_C(4)) * (uint64_t)(v29), 64);
    v36 = mk_i_udivrem(v35, UINT64_C(64), 1);
    v37 = !(((v36) == (UINT64_C(0))));
    if (v37) {
        v38 = mk_fn32(&((*v2)), v23, v17, UINT64_C(10));
        v23 = v38;
    }
    v39 = mk_fn33(&((*v2)), v23, v17, &(mk_slice_uint8_t){ .data = (uint8_t *)mk_const13.data, .len = UINT64_C(9) });
    v23 = v39;
    v40 = mk_fn33(&((*v2)), v23, v17, &((*v0)));
    v23 = v40;
    v41 = mk_fn33(&((*v2)), v23, v17, &(mk_slice_uint8_t){ .data = (uint8_t *)mk_const14.data, .len = UINT64_C(5) });
    v23 = v41;
    v42 = mk_fn32(&((*v2)), v23, v17, UINT64_C(10));
    v23 = v42;
    v43 = (mk_e0){ .tag = UINT32_C(2) };
    v44 = (mk_s4){ 1, v43, v17 };
    return v44;
}
__attribute__((noinline,used)) uint8_t mk_fn38(mk_slice_uint8_t *v0, uint64_t v1) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    MK_UNUSED_LOCAL mk_a32_uint8_t v10;
    MK_UNUSED_LOCAL uint64_t v2, v7, v8, v11, v17, v18;
    MK_UNUSED_LOCAL uint8_t v3, v4, v5, v6, v9, v12, v13, v14, v15, v16, v19;
    v2 = UINT64_C(0);
    v3 = 0;
    v4 = 0;
    v5 = 0;
    for (;;) {
        v6 = ((uint64_t)(v2) < (uint64_t)(UINT64_C(32)));
        if (!(v6)) break;
        v7 = mk_i_narrow((uint64_t)(v1) + (uint64_t)(v2), 64);
        v8 = ((v7) < ((*v0)).len ? (v7) : (v7) % (((*v0)).len + (((*v0)).len == 0)));
        v9 = (*v0).data[v8];
        v10 = (mk_a32_uint8_t){ .data = { UINT64_C(255), UINT64_C(255), UINT64_C(255), UINT64_C(255), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(255), UINT64_C(255), UINT64_C(255), UINT64_C(255), UINT64_C(255), UINT64_C(255), UINT64_C(255), UINT64_C(255), UINT64_C(188), UINT64_C(230), UINT64_C(250), UINT64_C(173), UINT64_C(167), UINT64_C(23), UINT64_C(158), UINT64_C(132), UINT64_C(243), UINT64_C(185), UINT64_C(202), UINT64_C(194), UINT64_C(252), UINT64_C(99), UINT64_C(37), UINT64_C(81) } };
        v11 = (v2) % UINT64_C(32);
        v12 = v10.data[v11];
        v13 = !(v4);
        if (v13) {
            v14 = ((uint64_t)(v9) < (uint64_t)(v12));
            if (v14) {
                v5 = 1;
                v4 = 1;
            }
            else {
                v15 = ((uint64_t)(v9) > (uint64_t)(v12));
                if (v15) {
                    v4 = 1;
                }
            }
        }
        v16 = !(((v9) == (UINT64_C(0))));
        if (v16) {
            v3 = 1;
        }
        v17 = v2;
        v18 = mk_i_narrow((uint64_t)(v17) + (uint64_t)(UINT64_C(1)), 64);
        v2 = v18;
    }
    if (v3) {
        v19 = v5;
    }
    else {
        v19 = 0;
    }
    return v19;
}
static mk_s3 mk_fn39(mk_e0 v0) {
    (void)&v0;
    mk_s3 v1;
    (void)&v1;
    v1 = (mk_s3){ 0, v0, UINT64_C(0), UINT64_C(0), 0 };
    return v1;
}
static mk_s3 mk_fn40(mk_slice_uint8_t *v0, uint64_t v1, uint64_t v2) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    MK_UNUSED_LOCAL mk_e0 v10, v14, v25, v36, v47, v57, v71, v81, v97, v112, v129, v136, v138;
    MK_UNUSED_LOCAL mk_s1 v3, v4, v18, v19, v40, v41, v67, v68, v93, v94, v101, v102;
    MK_UNUSED_LOCAL mk_s3 v11, v15, v26, v37, v48, v58, v72, v82, v98, v113, v130, v137, v140;
    MK_UNUSED_LOCAL uint64_t v12, v16, v17, v27, v28, v29, v32, v33, v38, v39, v49, v50, v51, v54, v59, v60;
    MK_UNUSED_LOCAL uint64_t v63, v66, v73, v74, v75, v78, v83, v84, v86, v89, v92, v99, v100, v109, v110, v114;
    MK_UNUSED_LOCAL uint64_t v115, v116, v119, v120, v124, v125, v126, v131, v132, v133, v134, v139;
    MK_UNUSED_LOCAL uint8_t v5, v6, v7, v8, v9, v13, v20, v21, v22, v23, v24, v30, v31, v34, v35, v42;
    MK_UNUSED_LOCAL uint8_t v43, v44, v45, v46, v52, v53, v55, v56, v61, v62, v64, v65, v69, v70, v76, v77;
    MK_UNUSED_LOCAL uint8_t v79, v80, v85, v87, v88, v90, v91, v95, v96, v103, v104, v105, v106, v107, v108, v111;
    MK_UNUSED_LOCAL uint8_t v117, v118, v121, v122, v123, v127, v128, v135;
    v3 = mk_fn9(&((*v0)), v1, v2);
    v4 = v3;
    v5 = v4.f0;
    v6 = !(v5);
    if (v6) {
        v7 = 1;
    }
    else {
        v8 = v4.f1;
        v9 = !(((v8) == (UINT64_C(48))));
        v7 = v9;
    }
    if (v7) {
        v10 = (mk_e0){ .tag = UINT32_C(6) };
        v11 = mk_fn39(v10);
        return v11;
    }
    v12 = v4.f3;
    v13 = !(((v12) == (v2)));
    if (v13) {
        v14 = (mk_e0){ .tag = UINT32_C(8) };
        v15 = mk_fn39(v14);
        return v15;
    }
    v16 = v4.f2;
    v17 = v4.f3;
    v18 = mk_fn9(&((*v0)), v16, v17);
    v19 = v18;
    v20 = v19.f0;
    v21 = !(v20);
    if (v21) {
        v22 = 1;
    }
    else {
        v23 = v19.f1;
        v24 = !(((v23) == (UINT64_C(2))));
        v22 = v24;
    }
    if (v22) {
        v25 = (mk_e0){ .tag = UINT32_C(6) };
        v26 = mk_fn39(v25);
        return v26;
    }
    v27 = v19.f3;
    v28 = v19.f2;
    v29 = mk_i_narrow((uint64_t)(v27) - (uint64_t)(v28), 64);
    v30 = !(((v29) == (UINT64_C(1))));
    if (v30) {
        v31 = 1;
    }
    else {
        v32 = v19.f2;
        v33 = ((v32) < ((*v0)).len ? (v32) : (v32) % (((*v0)).len + (((*v0)).len == 0)));
        v34 = (*v0).data[v33];
        v35 = !(((v34) == (UINT64_C(1))));
        v31 = v35;
    }
    if (v31) {
        v36 = (mk_e0){ .tag = UINT32_C(10) };
        v37 = mk_fn39(v36);
        return v37;
    }
    v38 = v19.f3;
    v39 = v4.f3;
    v40 = mk_fn9(&((*v0)), v38, v39);
    v41 = v40;
    v42 = v41.f0;
    v43 = !(v42);
    if (v43) {
        v44 = 1;
    }
    else {
        v45 = v41.f1;
        v46 = !(((v45) == (UINT64_C(4))));
        v44 = v46;
    }
    if (v44) {
        v47 = (mk_e0){ .tag = UINT32_C(6) };
        v48 = mk_fn39(v47);
        return v48;
    }
    v49 = v41.f3;
    v50 = v41.f2;
    v51 = mk_i_narrow((uint64_t)(v49) - (uint64_t)(v50), 64);
    v52 = !(((v51) == (UINT64_C(32))));
    if (v52) {
        v53 = 1;
    }
    else {
        v54 = v41.f2;
        v55 = mk_fn38(&((*v0)), v54);
        v56 = !(v55);
        v53 = v56;
    }
    if (v53) {
        v57 = (mk_e0){ .tag = UINT32_C(11) };
        v58 = mk_fn39(v57);
        return v58;
    }
    v59 = v41.f3;
    v60 = v4.f3;
    v61 = ((uint64_t)(v59) < (uint64_t)(v60));
    if (v61) {
        v63 = ((v59) < ((*v0)).len ? (v59) : (v59) % (((*v0)).len + (((*v0)).len == 0)));
        v64 = (*v0).data[v63];
        v65 = ((v64) == (UINT64_C(160)));
        v62 = v65;
    }
    else {
        v62 = 0;
    }
    if (v62) {
        v66 = v4.f3;
        v67 = mk_fn9(&((*v0)), v59, v66);
        v68 = v67;
        v69 = v68.f0;
        v70 = !(v69);
        if (v70) {
            v71 = (mk_e0){ .tag = UINT32_C(7) };
            v72 = mk_fn39(v71);
            return v72;
        }
        v73 = v68.f3;
        v74 = v68.f2;
        v75 = mk_i_narrow((uint64_t)(v73) - (uint64_t)(v74), 64);
        v76 = !(((v75) == (UINT64_C(10))));
        if (v76) {
            v77 = 1;
        }
        else {
            v78 = v68.f2;
            v79 = mk_fn22(&((*v0)), v78, &(mk_slice_uint8_t){ .data = (uint8_t *)mk_const7.data, .len = UINT64_C(10) });
            v80 = !(v79);
            v77 = v80;
        }
        if (v77) {
            v81 = (mk_e0){ .tag = UINT32_C(9) };
            v82 = mk_fn39(v81);
            return v82;
        }
        v83 = v68.f3;
        v59 = v83;
    }
    v84 = UINT64_C(0);
    v85 = 0;
    v86 = v4.f3;
    v87 = ((uint64_t)(v59) < (uint64_t)(v86));
    if (v87) {
        v89 = ((v59) < ((*v0)).len ? (v59) : (v59) % (((*v0)).len + (((*v0)).len == 0)));
        v90 = (*v0).data[v89];
        v91 = ((v90) == (UINT64_C(161)));
        v88 = v91;
    }
    else {
        v88 = 0;
    }
    if (v88) {
        v92 = v4.f3;
        v93 = mk_fn9(&((*v0)), v59, v92);
        v94 = v93;
        v95 = v94.f0;
        v96 = !(v95);
        if (v96) {
            v97 = (mk_e0){ .tag = UINT32_C(7) };
            v98 = mk_fn39(v97);
            return v98;
        }
        v99 = v94.f2;
        v100 = v94.f3;
        v101 = mk_fn9(&((*v0)), v99, v100);
        v102 = v101;
        v103 = v102.f0;
        v104 = !(v103);
        if (v104) {
            v105 = 1;
        }
        else {
            v106 = v102.f1;
            v107 = !(((v106) == (UINT64_C(3))));
            v105 = v107;
        }
        if (v105) {
            v108 = 1;
        }
        else {
            v109 = v102.f3;
            v110 = v94.f3;
            v111 = !(((v109) == (v110)));
            v108 = v111;
        }
        if (v108) {
            v112 = (mk_e0){ .tag = UINT32_C(6) };
            v113 = mk_fn39(v112);
            return v113;
        }
        v114 = v102.f3;
        v115 = v102.f2;
        v116 = mk_i_narrow((uint64_t)(v114) - (uint64_t)(v115), 64);
        v117 = !(((v116) == (UINT64_C(66))));
        if (v117) {
            v118 = 1;
        }
        else {
            v119 = v102.f2;
            v120 = ((v119) < ((*v0)).len ? (v119) : (v119) % (((*v0)).len + (((*v0)).len == 0)));
            v121 = (*v0).data[v120];
            v122 = !(((v121) == (UINT64_C(0))));
            v118 = v122;
        }
        if (v118) {
            v123 = 1;
        }
        else {
            v124 = v102.f2;
            v125 = mk_i_narrow((uint64_t)(v124) + (uint64_t)(UINT64_C(1)), 64);
            v126 = ((v125) < ((*v0)).len ? (v125) : (v125) % (((*v0)).len + (((*v0)).len == 0)));
            v127 = (*v0).data[v126];
            v128 = !(((v127) == (UINT64_C(4))));
            v123 = v128;
        }
        if (v123) {
            v129 = (mk_e0){ .tag = UINT32_C(11) };
            v130 = mk_fn39(v129);
            return v130;
        }
        v131 = v102.f2;
        v132 = mk_i_narrow((uint64_t)(v131) + (uint64_t)(UINT64_C(1)), 64);
        v84 = v132;
        v85 = 1;
        v133 = v94.f3;
        v59 = v133;
    }
    v134 = v4.f3;
    v135 = !(((v59) == (v134)));
    if (v135) {
        v136 = (mk_e0){ .tag = UINT32_C(8) };
        v137 = mk_fn39(v136);
        return v137;
    }
    v138 = (mk_e0){ .tag = UINT32_C(6) };
    v139 = v41.f2;
    v140 = (mk_s3){ 1, v138, v139, v84, v85 };
    return v140;
}
static mk_e5 mk_fn41(mk_slice_uint8_t *v0, mk_s3 v1, mk_slice_uint8_t *v2, mk_slice_uint8_t *v3) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    mk_slice_uint8_t view2 = *v2;
    v2 = &view2;
    mk_slice_uint8_t view3 = *v3;
    v3 = &view3;
    (void)&v0;
    (void)&v1;
    (void)&v2;
    (void)&v3;
    MK_UNUSED_LOCAL mk_e0 v6, v13;
    MK_UNUSED_LOCAL mk_e5 v7, v14, v18, v19;
    MK_UNUSED_LOCAL uint64_t v8, v11, v15, v17;
    MK_UNUSED_LOCAL uint8_t v4, v5, v9, v10, v12, v16;
    v4 = v1.f0;
    v5 = !(v4);
    if (v5) {
        v6 = v1.f1;
        v7 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v6 } } };
        return v7;
    }
    v8 = ((*v2)).len;
    v9 = ((uint64_t)(v8) < (uint64_t)(UINT64_C(32)));
    if (v9) {
        v10 = 1;
    }
    else {
        v11 = ((*v3)).len;
        v12 = ((uint64_t)(v11) < (uint64_t)(UINT64_C(65)));
        v10 = v12;
    }
    if (v10) {
        v13 = (mk_e0){ .tag = UINT32_C(5) };
        v14 = (mk_e5){ .tag = UINT32_C(1), .u = { .v1 = { v13 } } };
        return v14;
    }
    v15 = v1.f2;
    (void)mk_fn24(&((*v0)), v15, &((*v2)), UINT64_C(32));
    v16 = v1.f4;
    if (v16) {
        v17 = v1.f3;
        (void)mk_fn24(&((*v0)), v17, &((*v3)), UINT64_C(65));
        v18 = (mk_e5){ .tag = UINT32_C(0), .u = { .v0 = { UINT64_C(65) } } };
        return v18;
    }
    v19 = (mk_e5){ .tag = UINT32_C(0), .u = { .v0 = { UINT64_C(0) } } };
    return v19;
}
static mk_s3 mk_fn42(mk_slice_uint8_t *v0) {
    mk_slice_uint8_t view0 = *v0;
    v0 = &view0;
    (void)&v0;
    MK_UNUSED_LOCAL mk_e0 v9, v14, v25, v36, v47, v57, v68, v73;
    MK_UNUSED_LOCAL mk_s1 v2, v3, v18, v19, v40, v41, v61, v62;
    MK_UNUSED_LOCAL mk_s3 v10, v15, v26, v37, v48, v58, v69, v74, v77, v78;
    MK_UNUSED_LOCAL uint64_t v1, v11, v12, v16, v17, v27, v28, v29, v32, v33, v38, v39, v49, v50, v51, v54;
    MK_UNUSED_LOCAL uint64_t v59, v60, v70, v71, v75, v76;
    MK_UNUSED_LOCAL uint8_t v4, v5, v6, v7, v8, v13, v20, v21, v22, v23, v24, v30, v31, v34, v35, v42;
    MK_UNUSED_LOCAL uint8_t v43, v44, v45, v46, v52, v53, v55, v56, v63, v64, v65, v66, v67, v72;
    v1 = ((*v0)).len;
    v2 = mk_fn9(&((*v0)), UINT64_C(0), v1);
    v3 = v2;
    v4 = v3.f0;
    v5 = !(v4);
    if (v5) {
        v6 = 1;
    }
    else {
        v7 = v3.f1;
        v8 = !(((v7) == (UINT64_C(48))));
        v6 = v8;
    }
    if (v6) {
        v9 = (mk_e0){ .tag = UINT32_C(6) };
        v10 = mk_fn39(v9);
        return v10;
    }
    v11 = v3.f3;
    v12 = ((*v0)).len;
    v13 = !(((v11) == (v12)));
    if (v13) {
        v14 = (mk_e0){ .tag = UINT32_C(8) };
        v15 = mk_fn39(v14);
        return v15;
    }
    v16 = v3.f2;
    v17 = v3.f3;
    v18 = mk_fn9(&((*v0)), v16, v17);
    v19 = v18;
    v20 = v19.f0;
    v21 = !(v20);
    if (v21) {
        v22 = 1;
    }
    else {
        v23 = v19.f1;
        v24 = !(((v23) == (UINT64_C(2))));
        v22 = v24;
    }
    if (v22) {
        v25 = (mk_e0){ .tag = UINT32_C(6) };
        v26 = mk_fn39(v25);
        return v26;
    }
    v27 = v19.f3;
    v28 = v19.f2;
    v29 = mk_i_narrow((uint64_t)(v27) - (uint64_t)(v28), 64);
    v30 = !(((v29) == (UINT64_C(1))));
    if (v30) {
        v31 = 1;
    }
    else {
        v32 = v19.f2;
        v33 = ((v32) < ((*v0)).len ? (v32) : (v32) % (((*v0)).len + (((*v0)).len == 0)));
        v34 = (*v0).data[v33];
        v35 = !(((v34) == (UINT64_C(0))));
        v31 = v35;
    }
    if (v31) {
        v36 = (mk_e0){ .tag = UINT32_C(10) };
        v37 = mk_fn39(v36);
        return v37;
    }
    v38 = v19.f3;
    v39 = v3.f3;
    v40 = mk_fn9(&((*v0)), v38, v39);
    v41 = v40;
    v42 = v41.f0;
    v43 = !(v42);
    if (v43) {
        v44 = 1;
    }
    else {
        v45 = v41.f1;
        v46 = !(((v45) == (UINT64_C(48))));
        v44 = v46;
    }
    if (v44) {
        v47 = (mk_e0){ .tag = UINT32_C(6) };
        v48 = mk_fn39(v47);
        return v48;
    }
    v49 = v41.f3;
    v50 = v41.f2;
    v51 = mk_i_narrow((uint64_t)(v49) - (uint64_t)(v50), 64);
    v52 = !(((v51) == (UINT64_C(19))));
    if (v52) {
        v53 = 1;
    }
    else {
        v54 = v41.f2;
        v55 = mk_fn22(&((*v0)), v54, &(mk_slice_uint8_t){ .data = (uint8_t *)mk_const6.data, .len = UINT64_C(19) });
        v56 = !(v55);
        v53 = v56;
    }
    if (v53) {
        v57 = (mk_e0){ .tag = UINT32_C(9) };
        v58 = mk_fn39(v57);
        return v58;
    }
    v59 = v41.f3;
    v60 = v3.f3;
    v61 = mk_fn9(&((*v0)), v59, v60);
    v62 = v61;
    v63 = v62.f0;
    v64 = !(v63);
    if (v64) {
        v65 = 1;
    }
    else {
        v66 = v62.f1;
        v67 = !(((v66) == (UINT64_C(4))));
        v65 = v67;
    }
    if (v65) {
        v68 = (mk_e0){ .tag = UINT32_C(6) };
        v69 = mk_fn39(v68);
        return v69;
    }
    v70 = v62.f3;
    v71 = v3.f3;
    v72 = !(((v70) == (v71)));
    if (v72) {
        v73 = (mk_e0){ .tag = UINT32_C(8) };
        v74 = mk_fn39(v73);
        return v74;
    }
    v75 = v62.f2;
    v76 = v62.f3;
    v77 = mk_fn40(&((*v0)), v75, v76);
    v78 = v77;
    return v78;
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
}
__attribute__((visibility("default"))) mk_e5 makoto_3pem_3pem_decode(const mk_slice_uint8_t *v0, const mk_slice_uint8_t *v1, mk_slice_uint8_t *v2) {
    return mk_fn6((mk_slice_uint8_t *)v0, (mk_slice_uint8_t *)v1, v2);
}
__attribute__((visibility("default"))) uint64_t makoto_3pem_3pem_encoded_len(uint64_t v0, uint64_t v1) {
    return mk_fn7(v0, v1);
}
__attribute__((visibility("default"))) mk_e5 makoto_3pem_3pem_encode(const mk_slice_uint8_t *v0, const mk_slice_uint8_t *v1, mk_slice_uint8_t *v2) {
    return mk_fn8((mk_slice_uint8_t *)v0, (mk_slice_uint8_t *)v1, v2);
}
__attribute__((visibility("default"))) mk_s1 makoto_3pem_3pem_read_tlv(const mk_slice_uint8_t *v0, uint64_t v1, uint64_t v2) {
    return mk_fn9((mk_slice_uint8_t *)v0, v1, v2);
}
__attribute__((visibility("default"))) mk_e5 makoto_3pem_3pem_ed25519_public(const mk_slice_uint8_t *v0, mk_slice_uint8_t *v1) {
    return mk_fn10((mk_slice_uint8_t *)v0, v1);
}
__attribute__((visibility("default"))) mk_e5 makoto_3pem_3pem_ed25519_private(const mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2) {
    return mk_fn11((mk_slice_uint8_t *)v0, v1, v2);
}
__attribute__((visibility("default"))) mk_e5 makoto_3pem_3pem_p256_public(const mk_slice_uint8_t *v0, mk_slice_uint8_t *v1) {
    return mk_fn12((mk_slice_uint8_t *)v0, v1);
}
__attribute__((visibility("default"))) mk_e5 makoto_3pem_3pem_p256_private(const mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2) {
    return mk_fn13((mk_slice_uint8_t *)v0, v1, v2);
}
__attribute__((visibility("default"))) mk_e5 makoto_3pem_3pem_p256_sec1(const mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2) {
    return mk_fn14((mk_slice_uint8_t *)v0, v1, v2);
}
__attribute__((visibility("default"))) mk_e5 makoto_3pem_3pem_ed25519_public_pem(const mk_slice_uint8_t *v0, mk_slice_uint8_t *v1) {
    return mk_fn15((mk_slice_uint8_t *)v0, v1);
}
__attribute__((visibility("default"))) mk_e5 makoto_3pem_3pem_ed25519_private_pem(const mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2) {
    return mk_fn16((mk_slice_uint8_t *)v0, v1, v2);
}
__attribute__((visibility("default"))) mk_e5 makoto_3pem_3pem_p256_public_pem(const mk_slice_uint8_t *v0, mk_slice_uint8_t *v1) {
    return mk_fn17((mk_slice_uint8_t *)v0, v1);
}
__attribute__((visibility("default"))) mk_e5 makoto_3pem_3pem_p256_private_pem(const mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2) {
    return mk_fn18((mk_slice_uint8_t *)v0, v1, v2);
}
__attribute__((visibility("default"))) mk_e5 makoto_3pem_3pem_p256_sec1_pem(const mk_slice_uint8_t *v0, mk_slice_uint8_t *v1, mk_slice_uint8_t *v2) {
    return mk_fn19((mk_slice_uint8_t *)v0, v1, v2);
}
