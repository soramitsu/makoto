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


typedef struct { uint8_t tag; uint64_t value; } mk_opt_uint64_t;
_Static_assert(offsetof(mk_opt_uint64_t, tag) == 0 && offsetof(mk_opt_uint64_t, value) >= sizeof(uint8_t), "mk_opt_uint64_t layout");
typedef struct { uint8_t sentinel; } mk_s0;
_Static_assert(sizeof(mk_s0) == 1, "mk_s0 layout");
typedef struct { uint32_t tag; union { struct { uint64_t f0; } v0; struct { mk_s0 f0; } v1; } u; } mk_e1;
_Static_assert(offsetof(mk_e1, tag) == 0, "mk_e1 layout");
typedef struct { uint8_t sentinel; } mk_unit;
_Static_assert(sizeof(mk_unit) == 1, "mk_unit layout");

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
extern void *mk_heap_alloc(uint64_t, uint64_t);
extern void *mk_heap_realloc(void *, uint64_t, uint64_t, uint64_t);
extern void mk_heap_free(void *, uint64_t, uint64_t);
static uint64_t mk_fn5(uint64_t v0);
static mk_opt_uint64_t mk_fn6(uint64_t v0);
static mk_unit mk_fn7(mk_opt_uint64_t v0);
static mk_unit mk_fn8(void);
static uint64_t mk_fn9(uint64_t v0);

static inline uint64_t mk_i_mask(unsigned width) {
    return UINT64_MAX >> ((64U - width) & 63U);
}

static inline uint64_t mk_i_narrow(uint64_t x, unsigned width) {
    return x & mk_i_mask(width);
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

static void mk_decimal(uint64_t magnitude, uint8_t negative) {
    unsigned char bytes[21];
    size_t i = sizeof bytes;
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

typedef struct { uint64_t a0; } mk_task9;
static void mk_task_entry9(void *block, void *ret) {
    mk_task9 args = *(mk_task9 *)block;
    mk_heap_free(block, sizeof(mk_task9), _Alignof(mk_task9));
    uint64_t result = mk_fn9(args.a0);
    memcpy(ret, &result, sizeof result);
}

static uint64_t mk_fn5(uint64_t v0) {
    (void)&v0;
    uint8_t v1;
    (void)&v1;
    uint64_t v2;
    (void)&v2;
    v1 = ((uint64_t)(v0) < (uint64_t)(UINT64_C(100)));
    if (v1) {
        v2 = mk_i_narrow((uint64_t)(v0) + (uint64_t)(UINT64_C(1)), 64);
    }
    else {
        v2 = UINT64_C(0);
    }
    return v2;
}
static mk_opt_uint64_t mk_fn6(uint64_t v0) {
    (void)&v0;
    mk_opt_uint64_t v1;
    (void)&v1;
    uint64_t v2;
    (void)&v2;
    mk_e1 v3;
    (void)&v3;
    mk_s0 v4;
    (void)&v4;
    mk_opt_uint64_t v5;
    (void)&v5;
    uint64_t v6;
    (void)&v6;
     {
        uint64_t task = 0;
        mk_task9 *block = mk_heap_alloc(sizeof(mk_task9), _Alignof(mk_task9));
        if (block) {
            block->a0 = v0;
            task = mk_rt_spawn(mk_task_entry9, block, sizeof(uint64_t));
            if (!task) {
                mk_heap_free(block, sizeof(mk_task9), _Alignof(mk_task9));
            }
        }
        v1 = task ? (mk_opt_uint64_t){ .tag = 1, .value = task } : (mk_opt_uint64_t){0};
    }
    if ((v1).tag) {
        v2 = (v1).value;
        v3 = (mk_e1){ .tag = UINT32_C(0), .u = { .v0 = { v2 } } };
    }
    else {
        v4 = (mk_s0){0};
        v3 = (mk_e1){ .tag = UINT32_C(1), .u = { .v1 = { v4 } } };
    }
    if ((v3).tag == UINT32_C(0)) {
        v6 = (v3).u.v0.f0;
        v5 = (mk_opt_uint64_t){ .tag = 1, .value = v6 };
    }
    else {
        v5 = (mk_opt_uint64_t){0};
    }
    return v5;
}
static mk_unit mk_fn7(mk_opt_uint64_t v0) {
    (void)&v0;
    uint64_t v1;
    (void)&v1;
    uint64_t v2;
    (void)&v2;
    if ((v0).tag) {
        v1 = (v0).value;
         {
            uint64_t joined;
            mk_rt_join(v1, &joined);
            v2 = joined;
        }
        mk_decimal(v2, 0);
        (void)fwrite("\012", 1, 1, stdout); (void)fflush(stdout);
    }
    else {
    }
    return (mk_unit){0};
}
static mk_unit mk_fn8(void) {
    MK_UNUSED_LOCAL mk_opt_uint64_t v0, v1, v2, v3, v4, v5, v6, v7;
    v0 = mk_fn6(UINT64_C(41));
    v1 = v0;
    v2 = mk_fn6(UINT64_C(42));
    v3 = v2;
    v4 = mk_fn6(UINT64_C(43));
    v5 = v4;
    v6 = mk_fn6(UINT64_C(44));
    v7 = v6;
    (void)mk_fn7(v1);
    (void)mk_fn7(v3);
    (void)mk_fn7(v5);
    (void)mk_fn7(v7);
    return (mk_unit){0};
}
static uint64_t mk_fn9(uint64_t v0) {
    (void)&v0;
    uint64_t v1;
    (void)&v1;
    v1 = mk_fn5(v0);
    return v1;
}
static void mk_entry(void *ret) {
    (void)&mk_fn5;
    (void)&mk_fn6;
    (void)&mk_fn7;
    (void)&mk_fn8;
    (void)&mk_fn9;
    (void)mk_fn8();
    *(uint8_t *)ret = 0;
}
int main(int argc, char **argv) {
    uint8_t status = 0;
    mk_rt_set_max_handles(UINT32_C(65536));
    mk_rt_main(argc, argv, mk_entry, &status, UINT32_C(4), UINT32_C(256));
    return (int)status;
}
