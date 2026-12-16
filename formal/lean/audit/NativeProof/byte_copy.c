// Run the real four byte-copy sites with the process allocator instrumented.
// Rename the entry and instrument allocations and explicit byte copies.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static size_t attempts, refuse, copies, reads, appends;

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "byte copy check failed at %d\n", __LINE__); exit(1); } } while (0)

static void *allocate(size_t n, size_t size) {
    if (++attempts == refuse) return NULL;
    void *result = calloc(n, size);
    if (!result) abort();
    return result;
}

static void *copy_bytes(void *dest, const void *src, size_t n) {
    CHECK(n && dest && src);
    ++copies;
    return memcpy(dest, src, n);
}

#undef calloc
#undef memcpy
#define calloc allocate
#define memcpy copy_bytes
#define main store_entry
#include "process.c"
#undef main
#undef calloc
#undef memcpy

static void reset(size_t failure) {
    attempts = 0;
    copies = 0;
    refuse = failure;
}

static void read_case(mk_s2 *store, mk_slice_uint8_t key, int hit, uint8_t *bytes, size_t n) {
    size_t cost = (key.len != 0) + (hit && n != 0);
    // Include refusal of the very next allocation. It must be unreachable.
    for (size_t i = 0; i <= cost + 1; ++i) {
        reset(i);
        mk_e8 result = mk_fn12(store, &key);
        ++reads;
        int fail = i != 0 && i <= cost;
        CHECK(attempts == (fail ? i : cost) && result.tag == (uint32_t)fail);
        CHECK(copies == (fail ? i - 1 : cost));
        if (fail) continue;
        mk_opt_mk_vec_uint8_t found = result.u.v0.f0;
        CHECK(found.tag == hit);
        if (hit) {
            mk_vec_uint8_t copy = found.value;
            CHECK(copy.len == n && copy.cap == n);
            if (n) {
                CHECK(copy.ptr && !memcmp(copy.ptr, bytes, n));
                // A subsequent lookup must still return the original bytes.
                copy.ptr[n - 1] ^= 0xff;
            }
            mk_drop_mk_vec_uint8_t(&copy);
        }
    }
}

static void lookup(size_t n) {
    uint8_t a = 'a', e = 'e', i = 'i', marker = 0xff, bytes[65];
    for (size_t j = 0; j < n; ++j) bytes[j] = (uint8_t)(j * 17 + n);
    mk_slice_uint8_t first = { &a, 1 }, second = { &e, 1 }, absent = { &i, 1 }, empty = {0};
    mk_slice_uint8_t payload = { n ? bytes : NULL, n }, other = { &marker, 1 };
    reset(0);
    mk_s2 store = mk_fn11();
    CHECK(!mk_fn13(&store, &first, &other).tag);
    CHECK(!mk_fn13(&store, &second, &payload).tag);
    CHECK(store.f0.f0.data[1].len == 2);
    read_case(&store, absent, 0, NULL, 0);
    read_case(&store, first, 1, &marker, 1);
    read_case(&store, second, 1, bytes, n);
    read_case(&store, empty, 0, NULL, 0);
    reset(0);
    CHECK(!mk_fn13(&store, &empty, &payload).tag);
    read_case(&store, empty, 1, bytes, n);
    mk_drop_mk_s2(&store);
}

static void append(size_t length, size_t capacity, size_t n, size_t failure) {
    uint8_t prefix[16], tail[18];
    for (size_t j = 0; j < length; ++j) prefix[j] = (uint8_t)('A' + j);
    for (size_t j = 0; j < n; ++j) tail[j] = (uint8_t)('a' + j);
    uint8_t *initial = capacity ? calloc(1, capacity) : NULL;
    CHECK(!capacity || initial);
    if (length) memcpy(initial, prefix, length);
    mk_s5 string = { .f0 = { initial, length, capacity } };
    mk_slice_uint8_t arg = { n ? tail : NULL, n };
    size_t request = length + n;
    int grow = request > capacity, fail = grow && failure;
    size_t expected = grow && !fail ? (request > 2 * capacity ? request : 2 * capacity) : capacity;
    reset(failure);
    mk_e9 result = mk_fn37(&string, &arg);
    ++appends;
    CHECK(attempts == (size_t)grow && result.tag == (uint32_t)fail);
    CHECK(copies == (fail ? 0 : (size_t)(n != 0) + (grow && capacity)));
    CHECK(string.f0.len == (fail ? length : request) && string.f0.cap == expected);
    if (!grow || fail) CHECK(string.f0.ptr == initial);
    if (length) CHECK(!memcmp(string.f0.ptr, prefix, length));
    if (n && !fail) CHECK(!memcmp(string.f0.ptr + length, tail, n));
    // String cloning has its own copy site and also reserves a fresh vector.
    reset(0);
    mk_e13 clone = mk_fn34(&string);
    CHECK(clone.tag == 0 && attempts == (size_t)(string.f0.len != 0) && copies == attempts);
    mk_vec_uint8_t copy = clone.u.v0.f0.f0;
    CHECK(copy.len == string.f0.len && copy.cap == copy.len);
    if (copy.len) CHECK(copy.ptr != string.f0.ptr && !memcmp(copy.ptr, string.f0.ptr, copy.len));
    mk_drop_mk_vec_uint8_t(&copy);
    mk_drop_mk_vec_uint8_t(&string.f0);
}

int main(void) {
    for (size_t n = 0; n <= 65; ++n) lookup(n);
    for (size_t capacity = 0; capacity <= 16; ++capacity)
        for (size_t length = 0; length <= capacity; ++length)
            for (size_t n = 0; n <= 18; ++n)
                for (size_t failure = 0; failure <= 1; ++failure)
                    append(length, capacity, n, failure);
    printf("%zu %zu\n", reads, appends);
    return 0;
}
