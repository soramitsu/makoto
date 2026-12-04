/* Stack-local and confined to one sequence of calls. A nonzero length is
 * the only live state. Both byte ranges belong to the enclosing caller. */
typedef struct {
    uint8_t *dst;
    const uint8_t *src;
    size_t len;
} mk_pending_copy;

static inline void mk_commit_copy(mk_pending_copy *p) {
    if (p->len) {
        memcpy(p->dst, p->src, p->len);
        p->len = 0;
    }
}

static inline int mk_hold_copy(mk_pending_copy *p, uint8_t *dst, const uint8_t *src, size_t len) {
    uintptr_t a = (uintptr_t)dst, b = (uintptr_t)src;
    if (!len || (a < b ? b - a : a - b) < len) return 0;
    *p = (mk_pending_copy){dst, src, len};
    return 1;
}

/* Finish a rightward move of [in,in+len) ending with the pending bytes.
 * The shift must fit in the prefix, so the move overwrites all of their
 * previous destination. Only the materialized prefix needs to move now. */
static inline int mk_shift_pending(mk_pending_copy *p, uint8_t *out, uint8_t *in, size_t len) {
    if (!p->len || p->len > len || (uintptr_t)out <= (uintptr_t)in) return 0;
    size_t prefix = len - p->len;
    if (p->dst != in + prefix || (uintptr_t)out - (uintptr_t)in > prefix) return 0;
    /* Guard against the prefix move or the final copy clobbering its source. */
    uintptr_t dst = (uintptr_t)out, src = (uintptr_t)p->src;
    if (src < dst ? dst - src < p->len : src - dst < len) return 0;
    __builtin_memmove(out, in, prefix);
    p->dst = out + prefix;
    return 1;
}

/* Disjoint prefix reads and writes may precede the checksum. */
static inline void mk_observe_byte(mk_pending_copy *p, const uint8_t *at) {
    if (p->len && ((uintptr_t)at - (uintptr_t)p->dst < p->len ||
                   (uintptr_t)at - (uintptr_t)p->src < p->len)) mk_commit_copy(p);
}

static inline uint64_t mk_consume_copy(mk_pending_copy *p, const uint8_t *data, size_t len) {
    (void)&mk_shift_pending;
    (void)&mk_observe_byte;
    if (p->len && p->len <= len && data + (len - p->len) == p->dst) {
        size_t count = p->len;
        p->len = 0;
        return mk_crc64_prefix_copy(data, len - count, p->src, count, p->dst);
    }
    mk_commit_copy(p);
    return mk_crc64_xz(data, len);
}
