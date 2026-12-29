/* provider_cases inserts the pinned C fragments into a disposable copy. */
#include <stdint.h>
#include <stddef.h>
#define EINVAL 22
#define ossl_inline inline
__declspec(dllimport) _Noreturn void ExitProcess(unsigned long status);
/* PROVIDER */

static const uint64_t states[][32] = { /* INPUTS */ };
static const uint32_t costs[][6] = { /* COSTS */ };

static int dimensions(uint32_t memory, uint32_t time, uint32_t lanes, const uint32_t *expected) {
    const uint64_t cap = 32, used = 1, passcap = 1, saltlen = 8;
    /* GUARD */
    struct {
        uint32_t m_cost, lanes, passes, t_cost, memory_blocks, segment_length, lane_length;
        void *memory;
    } context, *ctx = &context;
    ctx->m_cost = memory;
    ctx->t_cost = time;
    ctx->lanes = lanes;
    uint32_t memory_blocks, segment_length;
    /* LAYOUT */
    return ctx->segment_length == expected[3] && ctx->lane_length == expected[4] &&
           ctx->memory_blocks == expected[5] && ctx->passes == time ? 0 : 1;
}

_Noreturn void probe(void) {
    for (unsigned i = 0; i < sizeof costs / sizeof costs[0]; ++i) {
        const uint32_t *row = costs[i];
        int result = dimensions(row[0], row[1], row[2], row);
        if (result != (row[3] ? 0 : -EINVAL)) ExitProcess(1000 + i);
    }
    for (unsigned i = 0; i < sizeof states / sizeof states[0]; ++i) {
        uint64_t v[16];
        for (unsigned j = 0; j < 16; ++j) v[j] = states[i][j];
        PERMUTATION_P(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7],
                      v[8], v[9], v[10], v[11], v[12], v[13], v[14], v[15]);
        for (unsigned j = 0; j < 16; ++j) {
            if (v[j] != states[i][16 + j]) ExitProcess(2000 + i);
        }
    }
    ExitProcess(0);
}
