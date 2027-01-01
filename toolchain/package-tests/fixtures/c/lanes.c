static uint32_t mix(uint32_t x) {
    uint32_t a = (x * 739u) ^ (x >> 7);
    uint32_t b = (a + 167u) * (a ^ 303u);
    return (b >> 3) ^ ((b + x) * 109u);
}
int main(void) {
    uint32_t x = 0xffffffffu;
    for (unsigned i = 0; i < 300; ++i) {
        uint32_t a = mix(x), b = mix(x + 17u);
        mk_a2_uint32_t all = fn_pair(x), copy = fn_escape(x);
        if (all.data[0] != a || all.data[1] != b || copy.data[0] != a || copy.data[1] != b
            || fn_left(x) != a || fn_right(x) != b
            || fn_both(x) != (a ^ b)
            || fn_choose(x, 0) != b || fn_choose(x, 1) != a
            || fn_dynamic(x, i) != ((i & 1) ? b : a)) return 1;
        x = x * 1664525u + 1013904223u;
    }
    return 0;
}
