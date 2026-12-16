// Check the generated public C entry points on the full product of a small
// committee's report columns. Include both endpoints of the u64 view domain.
#include "emit.c"
#include <assert.h>
#include <stdio.h>

#ifdef NDEBUG
#error "Certificate comparisons need active assertions"
#endif

#define QC makoto_14iroha_sumeragi_8sumeragi_qc_shape
#define TIMEOUT makoto_14iroha_sumeragi_8sumeragi_timeout_shape

// These aliases follow the generated declarations in this pinned extraction.
typedef mk_s0 Context;
typedef mk_s1 Authority;
typedef mk_s3 Vote;
typedef mk_opt_mk_s3 Attachment;

static void certificates(Authority a, mk_slice_uint8_t aggregate) {
    unsigned calls = 0, accepted = 0;
    uint8_t bytes[2] = {7, 0};
    mk_slice_uint8_t bitmap = {bytes, 1};
    Vote qc = {{0}, a.f0, UINT64_MAX};
    for (unsigned i = 0; i < 80; ++i) {
        // Change each instance, epoch, epoch-context or height byte alone.
        qc.f1 = a.f0;
        if (i < 32) qc.f1.f0.data[i] ^= 1;
        else if (i < 40) qc.f1.f1 ^= UINT64_C(1) << (8 * (i - 32));
        else if (i < 72) qc.f1.f2.data[i - 40] ^= 1;
        else qc.f1.f3 ^= UINT64_C(1) << (8 * (i - 72));
        assert(!QC(a, qc, &bitmap, &aggregate));
        ++calls;
    }
    qc.f1 = a.f0;
    for (unsigned tag = 0; tag < 2; ++tag) {
        qc.f0.tag = tag;
        for (unsigned b = 0; b < 256; ++b) {
            bytes[0] = (uint8_t)b;
            for (bitmap.len = 0; bitmap.len <= 2; ++bitmap.len) {
                for (aggregate.len = 95; aggregate.len <= 97; ++aggregate.len) {
                    int valid = bitmap.len == 1 && aggregate.len == 96
                        && (b == 7 || b == 11 || b == 13 || b == 14);
                    assert(QC(a, qc, &bitmap, &aggregate) == valid);
                    ++calls;
                    accepted += valid;
                }
            }
        }
    }
    assert(calls == 4688 && accepted == 8);
    printf("Matched %u QC shapes (%u accepted)\n", calls, accepted);
}

static void timeouts(Authority a, mk_slice_uint8_t aggregate) {
    const uint64_t views[] = {0, 1, UINT64_MAX};
    const uint32_t choices[] = {0, 1, 2, 3, 4, UINT32_MAX};
    uint32_t seats[3];
    uint8_t flags[3], bits = 7;
    uint64_t values[3];
    mk_slice_uint32_t signers = {seats, 3};
    mk_slice_uint8_t present = {flags, 3}, bitmap = {&bits, 1}, empty = {&bits, 0};
    mk_slice_uint64_t reports = {values, 3};
    unsigned calls = 0, accepted = 0;
    for (unsigned order = 0; order < 216; ++order) {
        seats[0] = choices[order / 36];
        seats[1] = choices[(order / 6) % 6];
        seats[2] = choices[order % 6];
        int sorted = seats[0] < seats[1] && seats[1] < seats[2] && seats[2] < 4;
        for (unsigned mask = 0; mask < 8; ++mask) {
            for (unsigned triple = 0; triple < 27; ++triple) {
                // Represent reported values by a set of ranks, independently
                // of the running optional maximum in the original program.
                unsigned ranks = 0, code = triple;
                for (unsigned i = 0; i < 3; ++i, code /= 3) {
                    flags[i] = (mask >> i) & 1;
                    values[i] = views[code % 3];
                    if (flags[i]) ranks |= 1u << (code % 3);
                }
                unsigned best = ranks & 4 ? 3 : ranks & 2 ? 2 : ranks & 1 ? 1 : 0;
                for (unsigned now = 0; now < 3; ++now) {
                    // No attachment, then Prepare and Commit at each view.
                    for (unsigned id = 0; id <= 6; ++id) {
                        Vote qc = {{id > 3}, a.f0, id ? views[(id - 1) % 3] : 0};
                        Attachment high = {id != 0, qc};
                        int valid = sorted && id == best && best <= now + 1;
                        assert(TIMEOUT(a, a.f0, views[now], &signers, &present, &reports,
                                       &aggregate, high, id ? &bitmap : &empty,
                                       id ? &aggregate : &empty) == valid);
                        ++calls;
                        accepted += valid;
                    }
                }
            }
        }
    }
    // Four choices of omitted signer. For each of the three timeout
    // views there are 4, 5 or 6 legal (flag, value) pairs per position.
    assert(calls == 979776 && accepted == 4 * (64 + 125 + 216));
    printf("Matched %u timeout shapes (%u accepted)\n", calls, accepted);
}

int main(void) {
    Context context = {0};
    context.f1 = 2;
    context.f3 = 4;
    Authority a = {context, 4};
    uint8_t signature[97] = {0};
    mk_slice_uint8_t aggregate = {signature, 96};
    certificates(a, aggregate);
    timeouts(a, aggregate);
    return 0;
}
