/* Stack-local and confined to two adjacent calls. A nonzero length is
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

static inline uint64_t mk_consume_copy(mk_pending_copy *p, const uint8_t *data, size_t len) {
    if (p->len && p->len <= len && data + (len - p->len) == p->dst) {
        size_t count = p->len;
        p->len = 0;
        return mk_crc64_prefix_copy(data, len - count, p->src, count, p->dst);
    }
    mk_commit_copy(p);
    return mk_crc64_xz(data, len);
}
