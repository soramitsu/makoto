int main(int argc, char **argv) {
    uint64_t min = UINT64_C(1) << 63;
    uint64_t minus_one = UINT64_MAX;
    switch (argc == 1 ? 'v' : argv[1][0]) {
        case 'a': return CALL(min, minus_one, minus_one) != min;
        case 'b': return CALL(min, 1, minus_one) != min;
        default: return CALL(min, 1, 1) != min || CALL(min + 1, minus_one, 1) != min - 1 ||
                        CALL(min, 0, min) != 0 || CALL(min / 2, UINT64_MAX - 1, 1) != min;
    }
}
