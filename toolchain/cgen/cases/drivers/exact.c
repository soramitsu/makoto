/* The skip once took the limits of these loops modulo 2^64. */
static const uint64_t some[] = {0, 1, 2, 3, 5, 20, 39, 40, 41, UINT64_C(1) << 63, UINT64_MAX - 3, UINT64_MAX};
int main(void) {
    uint8_t x[40] = {0}, y[40] = {0};
    mk_slice_uint8_t a = {x, 40}, b = {y, 40};
    const unsigned count = sizeof some / sizeof *some;
    for (unsigned at = 0; at <= 40; at += 5) {
        if (at < 40) y[at] = 1;
        for (unsigned s = 0; s < count; s++) for (unsigned i = 0; i < count; i++) for (unsigned j = 0; j < count; j++) {
            const uint64_t start = some[s], n = some[i], k = some[j];
            uint64_t below = 0, above = start;
            while (below < 40 && n > k && below < n - k && x[below] == y[below]) below++;
            while (above < 40 && n > k && above < n - k && x[above] == y[above]) above++;
            if (BELOW(&a, &b, n, k) != below) return 1;
            if (ABOVE(&a, &b, start, n, k) != above) return 2;
        }
        if (at < 40) y[at] = 0;
    }
    return 0;
}
