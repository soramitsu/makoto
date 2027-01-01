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
#if defined(__clang__)
#define MK_ATOMIC_LOAD(p) __c11_atomic_load((p), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_STORE(p, v) __c11_atomic_store((p), (v), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_SWAP(p, v) __c11_atomic_exchange((p), (v), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_CAS(p, e, v) __c11_atomic_compare_exchange_strong((p), (e), (v), __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)
#define MK_ATOMIC_FETCH_ADD(p, v) __c11_atomic_fetch_add((p), (v), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_FETCH_SUB(p, v) __c11_atomic_fetch_sub((p), (v), __ATOMIC_SEQ_CST)
#else
#define MK_ATOMIC_LOAD(p) __atomic_load_n((p), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_STORE(p, v) __atomic_store_n((p), (v), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_SWAP(p, v) __atomic_exchange_n((p), (v), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_CAS(p, e, v) __atomic_compare_exchange_n((p), (e), (v), 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST)
#define MK_ATOMIC_FETCH_ADD(p, v) __atomic_fetch_add((p), (v), __ATOMIC_SEQ_CST)
#define MK_ATOMIC_FETCH_SUB(p, v) __atomic_fetch_sub((p), (v), __ATOMIC_SEQ_CST)
#endif


typedef struct { uint32_t word; } mk_lock;
_Static_assert(sizeof(mk_lock) == 4, "mk_lock layout");
typedef struct { mk_lock lock; uint64_t value; } mk_mutex_uint64_t;
_Static_assert(offsetof(mk_mutex_uint64_t, lock) == 0, "mk_mutex_uint64_t layout");
typedef struct { _Atomic uint64_t rc; mk_mutex_uint64_t value; } mk_rc_mk_mutex_uint64_t;
_Static_assert(offsetof(mk_rc_mk_mutex_uint64_t, rc) == 0, "mk_rc_mk_mutex_uint64_t layout");
typedef mk_rc_mk_mutex_uint64_t *mk_shared_mk_mutex_uint64_t;
typedef struct { _Atomic uint64_t value; } mk_atomic_uint64_t;
_Static_assert(offsetof(mk_atomic_uint64_t, value) == 0 && sizeof(mk_atomic_uint64_t) == sizeof(uint64_t), "mk_atomic_uint64_t layout");
typedef struct { _Atomic uint64_t rc; mk_atomic_uint64_t value; } mk_rc_mk_atomic_uint64_t;
_Static_assert(offsetof(mk_rc_mk_atomic_uint64_t, rc) == 0, "mk_rc_mk_atomic_uint64_t layout");
typedef mk_rc_mk_atomic_uint64_t *mk_shared_mk_atomic_uint64_t;
typedef struct { uint8_t sentinel; } mk_unit;
_Static_assert(sizeof(mk_unit) == 1, "mk_unit layout");
typedef struct { uint8_t tag; uint64_t value; } mk_opt_uint64_t;
_Static_assert(offsetof(mk_opt_uint64_t, tag) == 0 && offsetof(mk_opt_uint64_t, value) >= sizeof(uint8_t), "mk_opt_uint64_t layout");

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
extern void mk_rt_lock(mk_lock *);
extern void mk_rt_unlock(mk_lock *);
extern void *mk_heap_alloc(uint64_t, uint64_t);
extern void *mk_heap_realloc(void *, uint64_t, uint64_t, uint64_t);
extern void mk_heap_free(void *, uint64_t, uint64_t);
static uint64_t mk_fn5(uint64_t *restrict v0);
static uint64_t mk_fn6(uint64_t *restrict v0);
static uint64_t mk_fn7(mk_shared_mk_mutex_uint64_t v0, mk_shared_mk_atomic_uint64_t v1, uint64_t v2);
static mk_unit mk_fn8(void);
static _Noreturn void mk_checked_fault(const char *message, size_t length, int status) {
    (void)fwrite(message, 1, length, stderr);
    exit(status);
}

static inline uint64_t mk_i_mask(unsigned width) {
    return UINT64_MAX >> ((64U - width) & 63U);
}

static inline uint64_t mk_i_narrow(uint64_t x, unsigned width) {
    return x & mk_i_mask(width);
}

static inline int mk_i_add_fails(uint64_t a, uint64_t b, unsigned width, int is_signed) {
    uint64_t result = mk_i_narrow(a + b, width);
    uint64_t sign = UINT64_C(1) << ((width - 1U) & 63U);
    if (is_signed) return ((a ^ result) & (b ^ result) & sign) != 0;
    return result < a;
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

static void mk_drop_mk_shared_mk_mutex_uint64_t(mk_shared_mk_mutex_uint64_t *x);
static void mk_drop_mk_shared_mk_atomic_uint64_t(mk_shared_mk_atomic_uint64_t *x);
static void mk_drop_mk_shared_mk_mutex_uint64_t(mk_shared_mk_mutex_uint64_t *x) {
    mk_rc_mk_mutex_uint64_t *p = *x;
    if (!p || MK_ATOMIC_FETCH_SUB(&p->rc, 1) != 1) return;
    mk_heap_free(p, sizeof(mk_rc_mk_mutex_uint64_t), _Alignof(mk_rc_mk_mutex_uint64_t));
}
static void mk_drop_mk_shared_mk_atomic_uint64_t(mk_shared_mk_atomic_uint64_t *x) {
    mk_rc_mk_atomic_uint64_t *p = *x;
    if (!p || MK_ATOMIC_FETCH_SUB(&p->rc, 1) != 1) return;
    mk_heap_free(p, sizeof(mk_rc_mk_atomic_uint64_t), _Alignof(mk_rc_mk_atomic_uint64_t));
}
typedef struct { mk_shared_mk_mutex_uint64_t a0; mk_shared_mk_atomic_uint64_t a1; uint64_t a2; } mk_task7;
static void mk_task_entry7(void *block, void *ret) {
    mk_task7 args = *(mk_task7 *)block;
    mk_heap_free(block, sizeof(mk_task7), _Alignof(mk_task7));
    uint64_t result = mk_fn7(args.a0, args.a1, args.a2);
    memcpy(ret, &result, sizeof result);
}

static uint64_t mk_fn5(uint64_t *restrict v0) {
    (void)&v0;
    uint64_t v1;
    (void)&v1;
    if (mk_i_add_fails((*v0), UINT64_C(1), 64, 0)) {
        mk_checked_fault("\155\141\151\156\072\072\142\165\155\160\043\163\060\056\157\166\145\162\146\154\157\167\056\061\040\074\147\145\156\145\162\141\164\145\144\076\012", 37, 102);
    }
    v1 = mk_i_narrow((uint64_t)((*v0)) + (uint64_t)(UINT64_C(1)), 64);
    (*v0) = v1;
    return v1;
}
static uint64_t mk_fn6(uint64_t *restrict v0) {
    (void)&v0;
    return (*v0);
}
static uint64_t mk_fn7(mk_shared_mk_mutex_uint64_t v0, mk_shared_mk_atomic_uint64_t v1, uint64_t v2) {
    (void)&v0;
    (void)&v1;
    (void)&v2;
    uint64_t v3;
    (void)&v3;
    uint8_t v4;
    (void)&v4;
    uint64_t v5;
    (void)&v5;
    uint64_t v6;
    (void)&v6;
    uint64_t v7;
    (void)&v7;
    v3 = UINT64_C(0);
    for (;;) {
        v4 = ((uint64_t)(v3) < (uint64_t)(v2));
        if (!(v4)) break;
        mk_rt_lock(&((v0)->value).lock);
        v5 = mk_fn5(&((v0)->value).value);
        mk_rt_unlock(&((v0)->value).lock);
        v6 = MK_ATOMIC_FETCH_ADD(&((v1)->value).value, UINT64_C(1));
        mk_rt_yield();
        if (mk_i_add_fails(v3, UINT64_C(1), 64, 0)) {
            mk_checked_fault("\155\141\151\156\072\072\167\157\162\153\145\162\043\163\066\056\157\166\145\162\146\154\157\167\056\061\040\074\147\145\156\145\162\141\164\145\144\076\012", 39, 102);
        }
        v7 = mk_i_narrow((uint64_t)(v3) + (uint64_t)(UINT64_C(1)), 64);
        v3 = v7;
    }
    mk_drop_mk_shared_mk_mutex_uint64_t(&(v0));
    mk_drop_mk_shared_mk_atomic_uint64_t(&(v1));
    return v2;
}
static mk_unit mk_fn8(void) {
    MK_UNUSED_LOCAL mk_atomic_uint64_t v1;
    MK_UNUSED_LOCAL mk_mutex_uint64_t v0;
    MK_UNUSED_LOCAL mk_opt_uint64_t v10, v15, v20, v25;
    MK_UNUSED_LOCAL mk_shared_mk_atomic_uint64_t v3, v5, v9, v14, v19, v24;
    MK_UNUSED_LOCAL mk_shared_mk_mutex_uint64_t v2, v4, v8, v13, v18, v23;
    MK_UNUSED_LOCAL uint64_t v6, v7, v11, v12, v16, v17, v21, v22, v26, v27;
    v0 = (mk_mutex_uint64_t){ .lock = {0}, .value = UINT64_C(0) };
    MK_ATOMIC_STORE(&(v1).value, UINT64_C(0));
     {
        mk_rc_mk_mutex_uint64_t *cell = mk_heap_alloc(sizeof(mk_rc_mk_mutex_uint64_t), _Alignof(mk_rc_mk_mutex_uint64_t));
        if (cell) {
            MK_ATOMIC_STORE(&cell->rc, 1);
            cell->value = v0;
        }
        v2 = cell ? cell : (mk_shared_mk_mutex_uint64_t){0};
    }
     {
        mk_rc_mk_atomic_uint64_t *cell = mk_heap_alloc(sizeof(mk_rc_mk_atomic_uint64_t), _Alignof(mk_rc_mk_atomic_uint64_t));
        if (cell) {
            MK_ATOMIC_STORE(&cell->rc, 1);
            cell->value = v1;
        }
        v3 = cell ? cell : (mk_shared_mk_atomic_uint64_t){0};
    }
    if (((v2) != 0)) {
        v4 = (v2);
        if (((v3) != 0)) {
            v5 = (v3);
            (void)MK_ATOMIC_FETCH_ADD(&(v4)->rc, 1);
            v8 = v4;
            (void)MK_ATOMIC_FETCH_ADD(&(v5)->rc, 1);
            v9 = v5;
             {
                uint64_t task = 0;
                mk_task7 *block = mk_heap_alloc(sizeof(mk_task7), _Alignof(mk_task7));
                if (block) {
                    block->a0 = v8;
                    block->a1 = v9;
                    block->a2 = UINT64_C(1000);
                    task = mk_rt_spawn(mk_task_entry7, block, sizeof(uint64_t));
                    if (!task) {
                        mk_drop_mk_shared_mk_mutex_uint64_t(&(block->a0));
                        mk_drop_mk_shared_mk_atomic_uint64_t(&(block->a1));
                        mk_heap_free(block, sizeof(mk_task7), _Alignof(mk_task7));
                    }
                }
                else {
                    mk_drop_mk_shared_mk_mutex_uint64_t(&(v8));
                    mk_drop_mk_shared_mk_atomic_uint64_t(&(v9));
                }
                v10 = task ? (mk_opt_uint64_t){ .tag = 1, .value = task } : (mk_opt_uint64_t){0};
            }
            (void)MK_ATOMIC_FETCH_ADD(&(v4)->rc, 1);
            v13 = v4;
            (void)MK_ATOMIC_FETCH_ADD(&(v5)->rc, 1);
            v14 = v5;
             {
                uint64_t task = 0;
                mk_task7 *block = mk_heap_alloc(sizeof(mk_task7), _Alignof(mk_task7));
                if (block) {
                    block->a0 = v13;
                    block->a1 = v14;
                    block->a2 = UINT64_C(1000);
                    task = mk_rt_spawn(mk_task_entry7, block, sizeof(uint64_t));
                    if (!task) {
                        mk_drop_mk_shared_mk_mutex_uint64_t(&(block->a0));
                        mk_drop_mk_shared_mk_atomic_uint64_t(&(block->a1));
                        mk_heap_free(block, sizeof(mk_task7), _Alignof(mk_task7));
                    }
                }
                else {
                    mk_drop_mk_shared_mk_mutex_uint64_t(&(v13));
                    mk_drop_mk_shared_mk_atomic_uint64_t(&(v14));
                }
                v15 = task ? (mk_opt_uint64_t){ .tag = 1, .value = task } : (mk_opt_uint64_t){0};
            }
            (void)MK_ATOMIC_FETCH_ADD(&(v4)->rc, 1);
            v18 = v4;
            (void)MK_ATOMIC_FETCH_ADD(&(v5)->rc, 1);
            v19 = v5;
             {
                uint64_t task = 0;
                mk_task7 *block = mk_heap_alloc(sizeof(mk_task7), _Alignof(mk_task7));
                if (block) {
                    block->a0 = v18;
                    block->a1 = v19;
                    block->a2 = UINT64_C(1000);
                    task = mk_rt_spawn(mk_task_entry7, block, sizeof(uint64_t));
                    if (!task) {
                        mk_drop_mk_shared_mk_mutex_uint64_t(&(block->a0));
                        mk_drop_mk_shared_mk_atomic_uint64_t(&(block->a1));
                        mk_heap_free(block, sizeof(mk_task7), _Alignof(mk_task7));
                    }
                }
                else {
                    mk_drop_mk_shared_mk_mutex_uint64_t(&(v18));
                    mk_drop_mk_shared_mk_atomic_uint64_t(&(v19));
                }
                v20 = task ? (mk_opt_uint64_t){ .tag = 1, .value = task } : (mk_opt_uint64_t){0};
            }
            (void)MK_ATOMIC_FETCH_ADD(&(v4)->rc, 1);
            v23 = v4;
            (void)MK_ATOMIC_FETCH_ADD(&(v5)->rc, 1);
            v24 = v5;
             {
                uint64_t task = 0;
                mk_task7 *block = mk_heap_alloc(sizeof(mk_task7), _Alignof(mk_task7));
                if (block) {
                    block->a0 = v23;
                    block->a1 = v24;
                    block->a2 = UINT64_C(1000);
                    task = mk_rt_spawn(mk_task_entry7, block, sizeof(uint64_t));
                    if (!task) {
                        mk_drop_mk_shared_mk_mutex_uint64_t(&(block->a0));
                        mk_drop_mk_shared_mk_atomic_uint64_t(&(block->a1));
                        mk_heap_free(block, sizeof(mk_task7), _Alignof(mk_task7));
                    }
                }
                else {
                    mk_drop_mk_shared_mk_mutex_uint64_t(&(v23));
                    mk_drop_mk_shared_mk_atomic_uint64_t(&(v24));
                }
                v25 = task ? (mk_opt_uint64_t){ .tag = 1, .value = task } : (mk_opt_uint64_t){0};
            }
            if ((v10).tag) {
                v11 = (v10).value;
                 {
                    uint64_t joined;
                    mk_rt_join(v11, &joined);
                    v12 = joined;
                }
            }
            else {
            }
            if ((v15).tag) {
                v16 = (v15).value;
                 {
                    uint64_t joined;
                    mk_rt_join(v16, &joined);
                    v17 = joined;
                }
            }
            else {
            }
            if ((v20).tag) {
                v21 = (v20).value;
                 {
                    uint64_t joined;
                    mk_rt_join(v21, &joined);
                    v22 = joined;
                }
            }
            else {
            }
            if ((v25).tag) {
                v26 = (v25).value;
                 {
                    uint64_t joined;
                    mk_rt_join(v26, &joined);
                    v27 = joined;
                }
            }
            else {
            }
            mk_rt_lock(&((v4)->value).lock);
            v6 = mk_fn6(&((v4)->value).value);
            mk_rt_unlock(&((v4)->value).lock);
            v7 = MK_ATOMIC_LOAD(&((v5)->value).value);
            mk_decimal(v6, 0);
            (void)fwrite("\012", 1, 1, stdout); (void)fflush(stdout);
            mk_decimal(v7, 0);
            (void)fwrite("\012", 1, 1, stdout); (void)fflush(stdout);
            mk_drop_mk_shared_mk_mutex_uint64_t(&(v4));
            mk_drop_mk_shared_mk_atomic_uint64_t(&(v5));
        }
        else {
            mk_drop_mk_shared_mk_mutex_uint64_t(&(v4));
        }
    }
    else {
        mk_drop_mk_shared_mk_atomic_uint64_t(&(v3));
    }
    return (mk_unit){0};
}
static void mk_entry(void *ret) {
    (void)&mk_fn5;
    (void)&mk_fn6;
    (void)&mk_fn7;
    (void)&mk_fn8;
    (void)mk_fn8();
    *(uint8_t *)ret = 0;
}
int main(int argc, char **argv) {
    uint8_t status = 0;
    mk_rt_set_max_handles(UINT32_C(65536));
    mk_rt_main(argc, argv, mk_entry, &status, UINT32_C(4), UINT32_C(1024));
    return (int)status;
}
