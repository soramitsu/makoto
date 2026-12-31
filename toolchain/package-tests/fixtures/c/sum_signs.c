int main(int argc, char **argv) {
    WORD min = (WORD)(UINT64_C(1) << (WIDTH - 1));
    WORD max = min - 1, minus_one = (WORD)UINT64_MAX;
    switch (argc == 1 ? 'v' : argv[1][0]) {
        case 'p': return CALL(max, 1, 1) != max;
        case 'n': return CALL(min, minus_one, minus_one) != min;
        case 'a': return CALL(max, 0, minus_one) != min;
        case 'b': return CALL(min, 0, 1) != max;
        default: return CALL(max, min, minus_one) != 0 || CALL(min, 0, 0) != min || CALL(max, 0, 0) != max;
    }
}
