static void check(mk_slice_uint8_t a, mk_slice_uint8_t b) {
    uint8_t want = a.len < b.len ? 0 : a.len > b.len ? 2 : 1;
    for (size_t i = 0; i < a.len && i < b.len; i++) {
        if (a.data[i] != b.data[i]) {
            want = a.data[i] < b.data[i] ? 0 : 2;
            break;
        }
    }
    if (RANK(&a, &b) != want || RANK(&b, &a) != 2 - want) abort();
}
int main(void) {
    uint8_t x[721] = {0}, y[723] = {0};
    for (size_t n = 0; n <= 720; n++) {
        mk_slice_uint8_t a = {n ? x + 1 : NULL, n}, b = {n ? y + 3 : NULL, n};
        check(a, b);
        check(a, (mk_slice_uint8_t){n ? x : NULL, n});
        if (!n) continue;
        check(a, (mk_slice_uint8_t){n == 1 ? NULL : y + 3, n - 1});
        for (size_t j = 0; j < n; j++) {
            a.data[j] = 127;
            b.data[j] = 255;
            if (j + 1 < n) a.data[j + 1] = 255;
            check(a, b);
            a.data[j] = b.data[j] = 0;
            if (j + 1 < n) a.data[j + 1] = 0;
        }
    }
    return 0;
}
