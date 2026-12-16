/* This is a pure operation on a bounded image, including malformed images
 * supplied by callers of the byte intrinsic. No call to getenv or strlen. */
static inline int64_t mk_env_lookup(const uint8_t *data, uint64_t size,
        const uint8_t *name, uint64_t len, uint8_t *out, uint64_t cap) {
    if (!len) return -22;
    for (uint64_t i = 0; i < len; ++i) {
        if (name[i] == '=' || !name[i]) return -22;
    }
    uint64_t pos = 0;
    while (pos < size) {
        uint64_t end = pos;
        while (end < size && data[end]) ++end;
        if (end == size) break;
        if (end - pos > len && data[pos + len] == '=') {
            uint64_t i = 0;
            while (i < len && data[pos + i] == name[i]) ++i;
            if (i == len) {
                uint64_t value = pos + len + 1, count = end - value;
                for (uint64_t j = 0; j < cap && j < count; ++j) out[j] = data[value + j];
                return (int64_t)count;
            }
        }
        pos = end + 1;
    }
    return -2;
}
