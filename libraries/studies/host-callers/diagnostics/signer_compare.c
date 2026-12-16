// Compile against the exact C implementation emitted by the checked library.
#include "emit.c"
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

#ifdef NDEBUG
#error "Signer comparisons need active assertions"
#endif

#define SIGNER(fn) makoto_14iroha_sumeragi_8sumeragi_##fn

static uint64_t whole_calls, prefix_calls, reads, accepted;

static void check(uint64_t n, const mk_slice_uint8_t *buf, uint64_t used, int valid) {
    assert(SIGNER(exact_signers_prefix)(n, buf, used) == valid);
    ++prefix_calls;
    if (used == buf->len) {
        assert(SIGNER(exact_signers)(n, buf) == valid);
        ++whole_calls;
    }
    if (valid) ++accepted;
}

int main(void) {
    uint8_t data[129] = {0};
    // Every possible one- and two-byte bitmap, including spare bits.
    for (unsigned n = 1; n <= 16; ++n) {
        unsigned bytes = (n + 7) / 8;
        for (unsigned v = 0; v < (1u << (8 * bytes)); ++v) {
            data[0] = (uint8_t)v;
            data[1] = (uint8_t)(v / 256);
            data[bytes] = 0xff;
            uint8_t original[3];
            memcpy(original, data, sizeof original);
            int ok = (v >> n) == 0 && (unsigned)__builtin_popcount(v) == (2 * n) / 3 + 1;
            mk_slice_uint8_t bitmap = {data, bytes};
            check(n, &bitmap, bytes, ok);
            for (unsigned bit = 0; bit <= 8 * bytes; ++bit) {
                assert(SIGNER(signer_bit)(&bitmap, bit) == ((v >> bit) & 1));
                ++reads;
            }
            assert(!SIGNER(signer_bit)(&bitmap, UINT32_MAX));
            ++reads;
            ++bitmap.len;
            check(n, &bitmap, bytes, ok);
            check(n, &bitmap, bytes + 1, 0);
            assert(memcmp(original, data, sizeof original) == 0);
        }
    }
    assert(whole_calls == 1052672 && prefix_calls == 1579008 && reads == 9457664 && accepted == 16114);

    // At each larger size, flip every bit in a canonical quorum in isolation.
    for (unsigned n = 17; n <= 1024; ++n) {
        unsigned bytes = (n + 7) / 8;
        mk_slice_uint8_t bitmap = {data, bytes};
        memset(data, 0, sizeof data);
        for (unsigned i = 0; i < 2 * n / 3 + 1; ++i) data[i / 8] |= 1u << (i % 8);
        uint8_t original[129];
        memcpy(original, data, sizeof data);
        check(n, &bitmap, bytes, 1);
        check(n, &bitmap, bytes - 1, 0);
        check(n, &bitmap, UINT64_MAX, 0);
        check(n, &bitmap, bytes + 1, 0);
        for (unsigned i = 0; i < 8 * bytes; ++i) {
            data[i / 8] ^= 1u << (i % 8);
            check(n, &bitmap, bytes, 0);
            data[i / 8] ^= 1u << (i % 8);
        }
        assert(memcmp(original, data, sizeof data) == 0);
    }
    assert(whole_calls == 1581872 && prefix_calls == 2111232 && reads == 9457664 && accepted == 17122);
    printf("Matched %" PRIu64 " whole bitmaps, %" PRIu64 " prefixes and %" PRIu64 " seat reads\n",
           whole_calls, prefix_calls, reads);
    return 0;
}
