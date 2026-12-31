/* Loops over two slices whose limits are exact integers. Release libraries give
 * them code that programs do not have. */
int main(void) {
    static uint8_t a[70], b[70];
    static uint32_t v[70], w[70];
    static uint64_t limbs[3] = {5, 0, 7};
    static struct mk_big_value large = {1, 3, limbs};
    const mk_big seed = {1, &large};
    const long before = mk_live_blocks;
    for (size_t n = 0; n <= 70; ++n) for (size_t k = 0; k <= n; ++k) {
        for (size_t i = 0; i < 70; ++i) { a[i] = b[i] = 7; v[i] = w[i] = 7; }
        if (k < n) { b[k] = 9; w[k] = 9; }
        mk_slice_uint8_t s = {a, n}, t = {b, n};
        mk_slice_uint32_t x = {v, n}, y = {w, n};
        if (SAME(&x, &y, seed) != (k == n)) return 1;
        if (FIRST(&s, &t, seed) != k) return 2;
        for (size_t cut = 0; cut <= n; cut += 5) {
            const size_t limit = n - cut < k ? n - cut : k;
            if (MINUS(&s, &t, n, cut) != limit || PLUS(&s, &t, n, cut) != limit) return 3;
        }
        /* Both limits lie below zero, where 64-bit arithmetic wraps around. */
        if (MINUS(&s, &t, 3, 5) || MINUS(&s, &t, 0, SIZE_MAX)) return 4;
        if (PLUS(&s, &t, 3, 5) || PLUS(&s, &t, 1, SIZE_MAX)) return 5;
        if (mk_live_blocks != before || large.refs != 1) return 6;
    }
    return 0;
}
