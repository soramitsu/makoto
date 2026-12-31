int main(int argc, char **argv) {
    uint64_t word;
    switch (argc == 1 ? 'v' : argv[1][0]) {
        case 'a': word=32768; break;
        case 'b': word=UINT64_C(0)-32769; break;
        case 'c': word=UINT64_C(0)-32768; break;
        case 'd': word=UINT64_MAX; break;
        case 'e': word=256; break;
        case 'f': word=32767; break;
        default: return CALL(0) != 0 || CALL(255) != 255;
    }
    return CALL(word) != (uint8_t)word;
}
