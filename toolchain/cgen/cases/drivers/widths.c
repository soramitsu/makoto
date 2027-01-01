#define CHECK(size, bits) do { \
    if (size(0) || size((uint##bits##_t)UINT##bits##_MAX) != bits) abort(); \
    for (unsigned i = 0; i < bits; ++i) { \
        uint##bits##_t x = (uint##bits##_t)(UINT64_C(1) << i); \
        if (size(x) != i + 1 || size((uint##bits##_t)(x - 1)) != i) abort(); \
    } \
} while (0)
int main(void) {
    CHECK(SIZE_U8, 8);
    CHECK(SIZE_U16, 16);
    CHECK(SIZE_U32, 32);
    CHECK(SIZE_U64, 64);
    CHECK(SIZE_USIZE, 64);
    return 0;
}
