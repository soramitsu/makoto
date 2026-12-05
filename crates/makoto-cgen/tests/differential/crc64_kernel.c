/* Oracle follows the reflected ECMA polynomial one bit at a time. */
static uint64_t reference(const uint8_t *p, size_t n) {
    uint64_t state = UINT64_MAX;
    for (size_t i = 0; i < n; ++i) {
        state ^= p[i];
        for (unsigned bit = 0; bit < 8; ++bit) {
            uint64_t low = state & 1;
            state >>= 1;
            if (low) state ^= UINT64_C(0xc96c5795d7870f42);
        }
    }
    return ~state;
}

static int matches(const uint8_t *p, size_t n) {
    uint64_t expected = reference(p, n);
    uint64_t actual = mk_crc64_xz(p, n);
    if (actual == expected) return 1;
    fprintf(stderr, "%zu bytes: got %016llx, expected %016llx\n", n,
            (unsigned long long)actual, (unsigned long long)expected);
    return 0;
}

/* The allocation ends exactly at the last writable byte. Distinct initial
 * contents expose missing stores, and a guard prefix exposes writes before dst. */
static int copy_matches(const uint8_t *p, size_t n, size_t offset) {
    uint8_t *storage = malloc(n + offset);
    if (!storage) return 0;
    uint8_t *dst = storage + offset;
    for (size_t i = 0; i < offset; ++i) storage[i] = 0xab;
    for (size_t i = 0; i < n; ++i) dst[i] = (uint8_t)~p[i];
    uint64_t sum = 0;
    int good = mk_crc64_try_copy(dst, p, n, &sum) && sum == reference(p, n);
    for (size_t i = 0; i < n; ++i) good &= dst[i] == p[i];
    for (size_t i = 0; i < offset; ++i) good &= storage[i] == 0xab;
    if (!good) fprintf(stderr, "fused copy failed at length %zu offset %zu\n", n, offset);
    free(storage);
    return good;
}

/* Split the same wire bytes in two places in memory. The existing prefix
 * sits immediately before dst, and the source ends exactly at the allocation
 * boundary. Check the entire allocation, including bytes outside the copy. */
static int prefix_matches(const uint8_t *wire, size_t prefix_len, size_t n, size_t offset) {
    size_t total = prefix_len + n;
    uint8_t *storage = malloc(offset + total);
    if (!storage) return 0;
    uint8_t *prefix = storage + offset, *dst = prefix + prefix_len;
    for (size_t i = 0; i < offset; ++i) storage[i] = 0xab;
    for (size_t i = 0; i < prefix_len; ++i) prefix[i] = wire[i];
    for (size_t i = 0; i < n; ++i) dst[i] = (uint8_t)~wire[prefix_len + i];
    uint64_t sum = mk_crc64_prefix_copy(prefix_len ? prefix : NULL, prefix_len,
                                        n ? wire + prefix_len : NULL, n, n ? dst : NULL);
    int good = sum == reference(wire, total);
    for (size_t i = 0; i < total; ++i) good &= prefix[i] == wire[i];
    for (size_t i = 0; i < offset; ++i) good &= storage[i] == 0xab;
    if (!good) fprintf(stderr, "prefix copy failed at split %zu + %zu offset %zu\n",
                       prefix_len, n, offset);
    free(storage);
    return good;
}

static int overlap_is_atomic(void) {
    uint8_t buf[64], before[64];
    uint64_t sum = 42;
    if (!mk_crc64_try_copy(NULL, NULL, 0, &sum) || sum != 0) return 0;
    if (mk_crc64_try_copy(buf, NULL, 1, &sum) ||
        mk_crc64_try_copy(NULL, buf, 1, &sum) || sum != 0) return 0;
    for (size_t i = 0; i < 64; ++i) buf[i] = before[i] = (uint8_t)i;
    for (size_t i = 0; i < 32; ++i) {
        if (mk_crc64_try_copy(buf, buf + i, 32, &sum) ||
            mk_crc64_try_copy(buf + i, buf, 32, &sum) || sum != 0) return 0;
        for (size_t j = 0; j < 64; ++j) if (buf[j] != before[j]) return 0;
    }
    if (!mk_crc64_try_copy(buf + 32, buf, 32, &sum) || sum != reference(before, 32)) return 0;
    for (size_t i = 0; i < 32; ++i) if (buf[32+i] != before[i]) return 0;
    return 1;
}

/* Compare every short prefix/shift combination against an eager snapshot.
 * Adjacent and partly overlapping source placements exercise the alias guards.
 */
static int relocated_copies(void) {
    uint8_t actual[128], expected[128];
    for (size_t prefix = 0; prefix <= 8; ++prefix)
        for (size_t n = 1; n <= 16; ++n)
            for (size_t shift = 0; shift <= 9; ++shift)
                for (size_t src = 0; src <= 64; ++src) {
                    size_t start = 16, at = start + prefix, len = prefix + n;
                    for (size_t i = 0; i < sizeof actual; ++i)
                        expected[i] = actual[i] = (uint8_t)(i * 13 + shift);
                    mk_pending_copy pending = {0};
                    int held = mk_hold_copy(&pending, actual + at, actual + src, n);
                    /* Overlap in the initial forward loop takes its scalar path. */
                    if (!held) continue;
                    memcpy(expected + at, expected + src, n);
                    memmove(expected + start + shift, expected + start, len);
                    int shifted = mk_shift_pending(&pending, actual + start + shift,
                                                   actual + start, len);
                    if (!shifted) {
                        mk_commit_copy(&pending);
                        memmove(actual + start + shift, actual + start, len);
                    }
                    uint64_t crc = mk_consume_copy(&pending, actual + start + shift, len);
                    if (crc != reference(expected + start + shift, len) ||
                        memcmp(actual, expected, sizeof actual)) return 0;
                }
    return 1;
}

int main(void) {
    if (!relocated_copies()) return 1;
    const uint8_t check[] = "123456789";
    if (!overlap_is_atomic() || mk_crc64_xz(NULL, 0) != 0 ||
        mk_crc64_prefix_copy(NULL, 0, NULL, 0, NULL) != 0 ||
        mk_crc64_xz(check, sizeof(check)-1) != UINT64_C(0x995dc9bbdf1939fa)) return 1;

    /* The final byte coincides with the end of the allocation at each length
     * and alignment. ASan catches even one extra byte read by a vector tail. */
    for (size_t n = 1; n <= 513; ++n) {
        for (size_t offset = 0; offset < 16; ++offset) {
            uint8_t *allocation = malloc(n + offset);
            if (!allocation) return 2;
            uint8_t *p = allocation + offset;
            for (size_t i = 0; i < n; ++i) p[i] = (uint8_t)(i * 31 + n + offset * 43);
            if (!matches(p, n) || !copy_matches(p, n, (7 * offset + n) % 16)) return 1;
            /* Include empty segments, short varint prefixes, and long prefixes
             * that take a different kernel than the following copy. */
            size_t split = (offset * 37 + n / 3) % (n + 1);
            if (!prefix_matches(p, split, n - split, 15 - offset) ||
                !prefix_matches(p, offset % (n + 1), n - offset % (n + 1), offset)) return 1;
            free(allocation);
        }
    }

    /* Each polynomial fold is linear, including the reflected wire update
     * after removing its constant init/xorout. Check every basis bit. */
    const size_t lengths[] = {8, 9, 10, 11, 12, 13, 14, 15,
                              16, 24, 25, 26, 27, 28, 29, 30, 31, 32, 64, 112, 120, 127,
                              128, 144, 240, 248, 255, 256, 385, 545};
    uint8_t basis[545] = {0};
    for (size_t i = 0; i < sizeof(lengths)/sizeof(lengths[0]); ++i) {
        size_t n = lengths[i];
        if (!matches(basis, n)) return 1;
        for (size_t bit = 0; bit < n * 8; ++bit) {
            basis[bit / 8] = (uint8_t)(1u << (bit % 8));
            if (!matches(basis, n)) return 1;
            basis[bit / 8] = 0;
        }
    }

    /* Vary each bit of an eight-byte seed independently before the short,
     * vector, and braided paths. The two segments have different lengths. */
    uint8_t seeded[8 + 545] = {0};
    for (size_t bit = 0; bit < 64; ++bit) {
        seeded[bit / 8] = (uint8_t)(1u << (bit % 8));
        for (size_t i = 0; i < sizeof(lengths)/sizeof(lengths[0]); ++i)
            if (!prefix_matches(seeded, 8, lengths[i], bit % 16)) return 1;
        seeded[bit / 8] = 0;
    }

    uint8_t long_input[65537];
    uint32_t seed = 943528061;
    for (size_t i = 0; i < sizeof(long_input); ++i) {
        seed = seed * UINT32_C(1664525) + UINT32_C(1013904223);
        long_input[i] = (uint8_t)(seed >> 24);
    }
    for (size_t i = 0; i < 128; ++i) {
        seed = seed * UINT32_C(1664525) + UINT32_C(1013904223);
        size_t n = 1 + (seed >> 8) % (sizeof(long_input) - 16);
        const uint8_t *p = long_input + (seed & 15);
        size_t split = seed % (n + 1);
        if (!copy_matches(p, n, (seed >> 4) & 15) ||
            !prefix_matches(p, split, n - split, (seed >> 4) & 15)) return 1;
    }
    return matches(long_input + 1, 65535) && matches(long_input, 65536) &&
           matches(long_input, 65537) ? 0 : 1;
}
