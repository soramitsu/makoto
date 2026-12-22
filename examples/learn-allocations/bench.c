// Append after the emitted functions. A zero output on failure is only
// written once the tag has been checked separately from the payload.
#define BATCH(name, fn, capacity)                                               \
int name(uint8_t *data, unsigned failures, uint8_t *out, size_t count) {         \
    mk_slice_uint32_t empty = {NULL, 0};                                        \
    for (size_t i = 0; i < count; ++i) {                                        \
        __asm__ __volatile__("" : : "r"(data) : "memory");                      \
        mk_slice_uint8_t x = {data + (i & 255), 1};                             \
        attempts = 0;                                                          \
        failed_prefix = failures;                                              \
        RESULT r = fn(&x, &empty, &empty);                                     \
        int bad = attempts != (failures ? 2 : 1) || r.tag != (failures == 2);   \
        if (!r.tag) {                                                          \
            mk_vec_uint8_t v = r.u.v0.f0;                                      \
            if (v.len != 1 || !v.ptr || v.cap != capacity) bad = 1;             \
            if (!bad) out[i] = v.ptr[0];                                       \
            free(v.ptr);                                                       \
        } else out[i] = 0;                                                     \
        if (bad) return 1;                                                     \
    }                                                                          \
    return 0;                                                                  \
}

BATCH(reference, BULK, 8)
BATCH(candidate, SMALL, 1)
