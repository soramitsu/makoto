// Exercise the examples in SearchC.changedHash, changedComparison and
// changedLookup. The variant functions come from the same process.c.
#define main store_main
#include "process.c"
#undef main
#include "variants.h"

#define CHECK(expr) do { if (!(expr)) { \
    fprintf(stderr, "search control failed at line %d: %s\n", __LINE__, #expr); return 1; \
} } while (0)

int main(void) {
    uint8_t data[] = {2, 3}, other[] = {2, 4};
    mk_s5 a = {{data, 2, 2}}, b = {{other, 2, 2}};
    CHECK(mk_fn25(&a) == 1);
    CHECK(zeroLength_25(&a) == 0);
    CHECK(firstByte_25(&a) == 0);
    CHECK(skipByte_25(&a) == 2);
    CHECK(wrongFactor_25(&a) == 3);
    CHECK(nextByte_25(&a) == 3);
    CHECK(wrongDivisor_25(&a) == 0);
    CHECK(quotient_25(&a) == 0);

    CHECK(mk_fn26(&a, &b) == 0);
    CHECK(skipComparison_26(&a, &b) == 1);
    CHECK(overlook_26(&a, &b) == 1);
    CHECK(mk_fn26(&a, &a) == 1);
    CHECK(shifted_26(&a, &a) == 0);

    uint8_t first[] = {1}, second[] = {5}, x[] = {3}, y[] = {7};
    mk_s5 k = {{first, 1, 1}}, v = {{second, 1, 1}};
    mk_s6 pairs[] = {{k, {x, 1, 1}}, {v, {y, 1, 1}}};
    mk_vec_mk_s6 xs = {pairs, 2, 2};
    CHECK(mk_fn25(&k) == mk_fn25(&v));
    mk_opt_uint64_t hit = mk_fn27(&xs, &v);
    CHECK(hit.tag == 1 && hit.value == 1);
    CHECK(skipEntry_27(&xs, &v).tag == 0);
    CHECK(firstEntry_27(&xs, &v).tag == 0);
    // The changed callee returns an out-of-range index. Never dereference it.
    hit = nextEntry_27(&xs, &v);
    CHECK(hit.tag == 1 && hit.value == xs.len);
    return 0;
}
