#ifdef __APPLE__
#define EXPECT_DISPATCH 1
#else
#define EXPECT_DISPATCH 0
#endif
static uint32_t words[65535], out[65535];
int main(void) {
    for (size_t i = 0; i < 65535; ++i) words[i] = (uint32_t)i * UINT32_C(2654435761);
    mk_slice_uint32_t d = {out, 65535}, s = {words, 65535};
    TRANSFORM(&d, &s, 0, 0, 65535, 1);
    if (dispatched != EXPECT_DISPATCH) return 1;
    for (size_t i = 0; i < 65535; ++i) {
        uint32_t fill = (words[i] >> 31) ? UINT32_C(0xffff0000) : 0;
        if (out[i] != (fill | (words[i] >> 16))) return 2;
    }
    return 0;
}
