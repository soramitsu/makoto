int main(void) {
    for (unsigned i = 0; i < 256; ++i) {
        mk_a8_uint32_t a = {{i}}, b = {{i+1}};
        mk_a64_uint8_t x, y;
        for (unsigned j = 0; j < 64; ++j) {
            x.data[j] = (uint8_t)(i + 3*j);
            y.data[j] = (uint8_t)(7*i - j);
        }
        mk_a64_uint8_t *next = i & 1 ? &x : &y;
        mk_a8_uint32_t left = a, right = b;
        fn_compress(&left, &x);
        fn_compress(&right, next);
        fn_joined(&a, &x, &b, next);
        if (memcmp(&a, &left, sizeof a) || memcmp(&b, &right, sizeof b)) return 1;
        fn_compress(&left, &x);
        fn_compress(&left, &y);
        fn_joined(&a, &x, &a, &y);
        if (memcmp(&a, &left, sizeof a)) return 2;
    }
#ifndef mk_sha256_pair_bytes
    uint32_t states[24] = {0};
    uint8_t msg[65] = {0};
    if (mk_sha256_pair_bytes(states, msg, states+7, msg, 1)) return 3;
    if (mk_sha256_pair_bytes(states, msg, states+8, (uint8_t *)states+31, 1)) return 4;
    if (!mk_sha256_pair_bytes(states, msg+1, states+8, msg, 1)) return 5;
#endif
    return 0;
}
