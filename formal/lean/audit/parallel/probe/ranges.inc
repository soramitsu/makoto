/* Plug the compiler's actual callbacks and wrappers into a flat word buffer.
   The reader independently computes each scalar destination and sentinel. */
#include <stdio.h>
#include <stdlib.h>
static void send(const uint64_t *words, size_t n) {
    if (fwrite(words, sizeof(uint64_t), n, stdout) != n) exit(3);
}
static uint64_t *fill(size_t n) {
    uint64_t *data = malloc(3 * n * sizeof(*data));
    if (!data) exit(4);
    for (size_t tag = 0; tag < 3; ++tag)
        for (size_t i = 0; i < n; ++i)
            data[tag*n + i] = (i+1)*UINT64_C(0x9e3779b97f4a7c15) + tag*UINT64_C(0x243f6a8885a308d3);
    return data;
}
static const uint64_t *arguments(unsigned shift, uint64_t *args) {
    if (!PAIR) *args = UINT64_C(0x243f6a8885a308d3);
    if (RUNTIME) args[!PAIR] = shift;
    return !PAIR || RUNTIME ? args : NULL;
}
static void range(mk_range_fn callback, size_t first, size_t n, int alias, unsigned shift) {
    uint64_t *mem = fill(24), args[2];
    const uint64_t *src[] = {alias == 1 ? mem : mem+24, alias == 2 ? mem : mem+48};
    const void *in = PAIR ? (const void *)src : (const void *)src[0];
    callback(mem, in, first, n, arguments(shift, args));
    send(mem, 72);
    free(mem);
}
int main(void) {
    const size_t spans[] = {0, 1, 7, 8, 9, 15, 16, 17};
    const unsigned shifts[] = {RUNTIME ? 0 : 30, 32, 63};
    const unsigned shift = RUNTIME ? 32 : 30;
    for (mk_interleave64 = 0; mk_interleave64 < 2; ++mk_interleave64) {
        for (size_t i = 0; i < 17; ++i)
            for (int a = 0; a <= 1 + PAIR; ++a)
                for (size_t k = 0; k < (RUNTIME ? 3 : 1); ++k)
                    range(ORIGINAL, i == 16 ? 24 : i >= 8 ? 3 : 0, i == 16 ? 0 : spans[i%8], a, shifts[k]);
        range(short_tail, 3, 9, 0, shift);
        range(short_stride, 3, 8, 1, shift);
        range(wrong_base, 3, 9, 0, shift);
    }
    mk_interleave64 = 1;
    for (int variant = 0; variant < 4; ++variant) {
        size_t n = variant < 2 ? 24 : 4*GRAIN+1;
        uint64_t *mem = fill(n), args[2];
        const uint64_t *src[] = {variant < 2 ? mem : mem+n, mem+2*n};
        const void *in = PAIR ? (const void *)src : (const void *)src[0];
        uint64_t *out = variant < 2 ? mem+1 : mem;
        const uint64_t *captures = arguments(shift, args);
        size_t count = variant < 2 ? 8 : n;
        workers_seen = 0;
        int accepted = variant == 1 ? wrong_guard(out, in, count, captures)
            : variant == 3 ? wrong_range(out, in, count, captures) : WRAPPER(out, in, count, captures);
        if (accepted != (variant != 0) || workers_seen != (variant < 2 ? 0 : 4)) return 2;
        send(mem, 3*n);
        free(mem);
    }
}
