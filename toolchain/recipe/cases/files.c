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
typedef struct { uint8_t data[19]; } mk_a19_uint8_t;
_Static_assert(offsetof(mk_a19_uint8_t, data) == 0 && sizeof(mk_a19_uint8_t) == 19 * sizeof(uint8_t), "mk_a19_uint8_t layout");
typedef struct { uint8_t data[6]; } mk_a6_uint8_t;
_Static_assert(offsetof(mk_a6_uint8_t, data) == 0 && sizeof(mk_a6_uint8_t) == 6 * sizeof(uint8_t), "mk_a6_uint8_t layout");
typedef struct { uint8_t data[7]; } mk_a7_uint8_t;
_Static_assert(offsetof(mk_a7_uint8_t, data) == 0 && sizeof(mk_a7_uint8_t) == 7 * sizeof(uint8_t), "mk_a7_uint8_t layout");

extern void mk_rt_main(int, char **, void (*)(void *), void *, uint32_t, uint32_t);
extern void mk_rt_main_single(int, char **, void (*)(void *), void *, uint32_t, uint32_t);
extern void mk_rt_set_max_handles(uint32_t);
extern uint64_t mk_rt_spawn(void (*)(void *, void *), void *, uint64_t);
extern void mk_rt_join(uint64_t, void *);
extern void mk_rt_detach(uint64_t, void (*)(void *));
extern void mk_rt_cancel(uint64_t);
extern void mk_rt_yield(void);
extern int64_t mk_rt_park(uint64_t);
extern void mk_rt_unpark(uint64_t);
extern uint64_t mk_rt_current(void);
extern uint64_t mk_rt_task_id(uint64_t);
extern uint32_t mk_rt_workers(void);
static const mk_a6_uint8_t mk_const0 = { .data = { UINT64_C(97), UINT64_C(98), UINT64_C(115), UINT64_C(101), UINT64_C(110), UINT64_C(116) } };
static const mk_a7_uint8_t mk_const1 = { .data = { UINT64_C(112), UINT64_C(114), UINT64_C(101), UINT64_C(115), UINT64_C(101), UINT64_C(110), UINT64_C(116) } };
extern int64_t mk_os_open(const uint8_t *, uint64_t, uint64_t, uint8_t);
static mk_unit mk_fn5(void);

static inline uint64_t mk_i_mask(unsigned width) {
    return UINT64_MAX >> ((64U - width) & 63U);
}

static inline int64_t mk_i_signed(uint64_t x, unsigned width) {
    uint64_t mask = mk_i_mask(width);
    x &= mask;
    if (width < 64) {
        // Bias the unsigned word around zero. Both cast operands fit in int64_t.
        uint64_t sign = (mask >> 1) + 1;
        return (int64_t)(x ^ sign) - (int64_t)sign;
    }
    if (x > (mask >> 1)) return -1 - (int64_t)(mask - x);
    return (int64_t)x;
}



static mk_unit mk_fn5(void) {
    mk_a19_uint8_t v0;
    (void)&v0;
    uint64_t v1;
    (void)&v1;
    uint64_t v2;
    (void)&v2;
    uint64_t v3;
    (void)&v3;
    uint8_t v4;
    (void)&v4;
    v0 = (mk_a19_uint8_t){ .data = { UINT64_C(47), UINT64_C(110), UINT64_C(111), UINT64_C(110), UINT64_C(101), UINT64_C(120), UINT64_C(105), UINT64_C(115), UINT64_C(116), UINT64_C(101), UINT64_C(110), UINT64_C(116), UINT64_C(47), UINT64_C(109), UINT64_C(97), UINT64_C(107), UINT64_C(111), UINT64_C(116), UINT64_C(111) } };
    v1 = UINT64_C(19);
    v2 = (uint64_t)mk_os_open(v0.data, UINT64_C(19), v1, UINT64_C(0));
    v3 = v2;
    v4 = (mk_i_signed(v3, 64) < mk_i_signed(UINT64_C(0), 64));
    if (v4) {
        if (UINT64_C(6)) (void)fwrite(mk_const0.data, 1, (size_t)UINT64_C(6), stdout);
    }
    else {
        if (UINT64_C(7)) (void)fwrite(mk_const1.data, 1, (size_t)UINT64_C(7), stdout);
    }
    (void)fwrite("\012", 1, 1, stdout); (void)fflush(stdout);
    return (mk_unit){0};
}
static void mk_entry(void *ret) {
    (void)&mk_fn5;
    (void)mk_fn5();
    *(uint8_t *)ret = 0;
}
int main(int argc, char **argv) {
    uint8_t status = 0;
    mk_rt_set_max_handles(UINT32_C(65536));
    mk_rt_main_single(argc, argv, mk_entry, &status, UINT32_C(0), UINT32_C(256));
    return (int)status;
}
