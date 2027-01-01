/* Observe the driver's allocator and one call frame. The Makoto side states
 * every expected block and word. This file only compares and records. */
#if !defined(__APPLE__)
#define _POSIX_C_SOURCE 200809L
#endif
#include "host.h"
#include <string.h>

/* The driver build includes host.h in front of every file. Only the
 * generated program may use the substituted names. */
#undef malloc
#undef calloc
#undef realloc
#undef free

static void need(int ok) { if (!ok) abort(); }

/* Each block carries its size in front of the payload. */
struct header { uint64_t size, live; };
_Static_assert(sizeof(struct header) == 16, "payload alignment");
#define LIVE UINT64_C(0x6d616b6f746f2121)

struct block { uint64_t address, size, align; };
static struct block slot[8];
static uint64_t requests, released, refused, registered;
static enum { IDLE, WATCHING, ARMED } state;

static void *allocate(size_t size) {
    need(size <= SIZE_MAX - sizeof(struct header));
    struct header *h = malloc(sizeof *h + size);
    if (!h) return NULL;
    h->size = size;
    h->live = LIVE;
    return h + 1;
}

/* Accept the next release only for its own block, exactly once. */
static int release(struct block event) {
    uint64_t i = released++;
    if (i >= 8) return 0;
    int same = event.address != 0 && slot[i].address == event.address && slot[i].size == event.size
        && slot[i].align == event.align;
    slot[i].address = 0;
    return same;
}

static int complete(uint64_t n) {
    if (released != n) return 0;
    for (int i = 0; i < 8; i++) if (slot[i].address) return 0;
    return 1;
}

static void prepare(const uint64_t *expected, size_t words) {
    need(words % 3 == 0 && words <= 24);
    memset(slot, 0, sizeof slot);
    if (words) memcpy(slot, expected, 8 * words);
    released = 0;
}

/* A watched call may only reserve its columns, and before any release. */
static void *request(size_t size, size_t align) {
    need(requests < 8 && released == 0);
    slot[requests].size = size;
    slot[requests].align = align;
    if (++requests == refused) return NULL;
    void *p = allocate(size);
    need(p != NULL); /* Distinguish a host failure from the injected one. */
    slot[requests - 1].address = (uintptr_t)p;
    return p;
}

void *host_malloc(size_t size) {
    need(state == IDLE);
    return allocate(size);
}

void *host_calloc(size_t count, size_t size) {
    need(state == IDLE && (size == 0 || count <= SIZE_MAX / size));
    void *p = allocate(count * size);
    if (p) memset(p, 0, count * size);
    return p;
}

void *host_realloc(void *p, size_t size, size_t align) {
    if (state == WATCHING) {
        need(p == NULL);
        return request(size, align);
    }
    need(state == IDLE);
    void *q = allocate(size);
    if (q && p) {
        struct header *h = (struct header *)p - 1;
        need(h->live == LIVE);
        memcpy(q, p, h->size < size ? h->size : size);
        h->live = 0;
        free(h);
    }
    return q;
}

void host_free(void *p, size_t align) {
    if (!p) return;
    struct header *h = (struct header *)p - 1;
    need(h->live == LIVE);
    if (state != IDLE) need(release((struct block){(uintptr_t)p, h->size, align}));
    h->live = 0;
    free(h);
}

uint64_t host_watch(uint64_t refuse) {
    need(state == IDLE);
    prepare(NULL, 0);
    requests = 0;
    refused = refuse;
    state = WATCHING;
    return 0;
}

uint64_t host_unwatch(void) {
    need(state == WATCHING);
    state = IDLE;
    for (int i = 0; i < 8; i++) need(slot[i].address == 0);
    return requests;
}

uint64_t host_request(uint64_t index, uint64_t word) {
    need(index < requests && word >= 1 && word <= 2);
    return word == 1 ? slot[index].size : slot[index].align;
}

uint64_t host_released(void) { return released; }

uint64_t host_events(const uint64_t *expected, size_t n, const uint64_t *events, size_t m) {
    need(state == IDLE && m % 3 == 0);
    prepare(expected, n);
    int same = 1;
    for (size_t i = 0; i < m && same; i += 3)
        same = release((struct block){events[i], events[i + 1], events[i + 2]});
    return same && complete(n / 3);
}

uint64_t host_arm(const uint64_t *expected, size_t n) {
    need(state == IDLE);
    prepare(expected, n);
    registered = n / 3;
    state = ARMED;
    return 0;
}

uint64_t host_disarm(void) {
    need(state == ARMED);
    state = IDLE;
    return complete(registered);
}

uint64_t host_place(const uint8_t *data, size_t n) { (void)n; return (uintptr_t)data; }

uint64_t host_place_words(const uint64_t *data, size_t n) { (void)n; return (uintptr_t)data; }

#if defined(__aarch64__)
struct column { uint64_t capacity, data, length; };
struct frame { uint64_t cache[16], ledger[12]; struct column column[8]; uint64_t suffix[44]; };
_Static_assert(sizeof(struct frame) == 768 && offsetof(struct frame, ledger) == 128
               && offsetof(struct frame, column) == 224 && offsetof(struct frame, suffix) == 416,
               "frame layout");
struct outcome { uint64_t accepted, code; };

/* The call under observation. It selects rows lo..hi of the eight columns
 * in the frame. Like the caller in native.mkt it refuses unequal columns
 * and an invalid range before it forms a pointer. */
struct outcome host_adapter(uint64_t *totals, const struct column *c, uint64_t lo, uint64_t hi);
struct outcome host_adapter(uint64_t *totals, const struct column *c, uint64_t lo, uint64_t hi) {
    struct outcome out = {0, 7};
    for (int i = 1; i < 8; i++) if (c[i].length != c[0].length) return out;
    if (lo > hi || hi > c[0].length || hi - lo > 65535) return out;
    size_t n = hi - lo;
    const uint64_t *word[7] = {0};
    for (int i = 1; i < 7; i++) word[i] = n ? (const uint64_t *)(uintptr_t)c[i].data + lo : NULL;
    const uint8_t *kind = n ? (const uint8_t *)(uintptr_t)c[0].data + lo : NULL;
    const uint8_t *flags = n ? (const uint8_t *)(uintptr_t)c[7].data + lo : NULL;
    out.code = host_batch(totals, 12, &out.accepted, 1, kind, n, word[1], n, word[2], n, word[3], n,
                          word[4], n, word[5], n, word[6], n, flags, n);
    return out;
}

/* X0 is the frame, X1 the X19..X28 pattern, X2 and X3 the range and X4 the
 * output. Keep the harness's own registers above the 768 bytes, with a real
 * FP/LR pair at SP+752 of the copy. Output words 0..12 are X19..X30 and SP
 * after the call. Words 13..18 are SP on entry, the return address, X0, the
 * original FP and LR, and the low byte of X1. The last 96 are the frame. */
void host_bridge(const struct frame *frame, const uint64_t *registers, uint64_t lo, uint64_t hi,
                 uint64_t *trace);
#ifdef __APPLE__
#define SYMBOL(name) "_" name
#define SECTION ".section __TEXT,__text,regular,pure_instructions\n"
#else
#define SYMBOL(name) name
#define SECTION ".text\n"
#endif
__asm__(SECTION
    ".p2align 2\n"
    ".globl " SYMBOL("host_bridge") "\n"
    SYMBOL("host_bridge") ":\n"
    "sub sp, sp, #112\n"
    "stp x19, x20, [sp,#16]\n"
    "stp x21, x22, [sp,#32]\n"
    "stp x23, x24, [sp,#48]\n"
    "stp x25, x26, [sp,#64]\n"
    "stp x27, x28, [sp,#80]\n"
    "stp x29, x30, [sp,#96]\n"
    "str x4, [sp]\n"
    "sub sp, sp, #768\n"
    "mov x9, sp\n"
    "mov x10, #48\n"
    "1:\n"
    "ldp x11, x12, [x0], #16\n"
    "stp x11, x12, [x9], #16\n"
    "subs x10, x10, #1\n"
    "b.ne 1b\n"
    "sub x9, x9, #16\n"
    "stp x29, x30, [x9]\n"
    "stp x29, x30, [x4,#128]\n"
    "mov x29, x9\n"
    "mov x9, sp\n"
    "str x9, [x4,#104]\n"
    "adr x9, 2f\n"
    "str x9, [x4,#112]\n"
    "ldp x19, x20, [x1]\n"
    "ldp x21, x22, [x1,#16]\n"
    "ldp x23, x24, [x1,#32]\n"
    "ldp x25, x26, [x1,#48]\n"
    "ldp x27, x28, [x1,#64]\n"
    "add x0, sp, #128\n"
    "add x1, sp, #224\n"
    "bl " SYMBOL("host_adapter") "\n"
    "2:\n"
    "ldr x4, [sp,#768]\n"
    "stp x19, x20, [x4]\n"
    "stp x21, x22, [x4,#16]\n"
    "stp x23, x24, [x4,#32]\n"
    "stp x25, x26, [x4,#48]\n"
    "stp x27, x28, [x4,#64]\n"
    "stp x29, x30, [x4,#80]\n"
    "mov x9, sp\n"
    "str x9, [x4,#96]\n"
    "str x0, [x4,#120]\n"
    "and x9, x1, #0xff\n"
    "str x9, [x4,#144]\n"
    "mov x9, sp\n"
    "add x4, x4, #152\n"
    "mov x10, #48\n"
    "3:\n"
    "ldp x11, x12, [x9], #16\n"
    "stp x11, x12, [x4], #16\n"
    "subs x10, x10, #1\n"
    "b.ne 3b\n"
    "add sp, sp, #768\n"
    "ldp x19, x20, [sp,#16]\n"
    "ldp x21, x22, [sp,#32]\n"
    "ldp x23, x24, [sp,#48]\n"
    "ldp x25, x26, [sp,#64]\n"
    "ldp x27, x28, [sp,#80]\n"
    "ldp x29, x30, [sp,#96]\n"
    "add sp, sp, #112\n"
    "ret\n");

uint64_t host_frame(const uint64_t *frame, size_t words, const uint64_t *registers, size_t ten,
                    uint64_t lo, uint64_t hi, uint64_t *trace, size_t count) {
    need(words == 96 && ten == 10 && count == 115);
    struct frame copy;
    memcpy(&copy, frame, sizeof copy);
    host_bridge(&copy, registers, lo, hi, trace);
    return 0;
}
#else
uint64_t host_frame(const uint64_t *frame, size_t words, const uint64_t *registers, size_t ten,
                    uint64_t lo, uint64_t hi, uint64_t *trace, size_t count) {
    (void)frame; (void)words; (void)registers; (void)ten; (void)lo; (void)hi; (void)trace; (void)count;
    abort(); /* The frame uses the ARM64 procedure call standard. */
}
#endif
