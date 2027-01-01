int main(int argc, char **argv) {
    uint8_t bytes[25];
    mk_slice_uint8_t data = {bytes, sizeof bytes};
    for (size_t i = 0; i < sizeof bytes; ++i) bytes[i] = (uint8_t)i;
    if (argc > 1) {
        switch (argv[1][0]) {
            case 'u': return (int)CALL(&data, 5, 4);
            case 'b': data.len = 4; return (int)CALL(&data, 0, 12);
            case 'e':
                data.len = 5;
                bytes[0] = 255;
                return CALL(&data, 0, 12) != 31 + 255 + OFFSET;
            case 'z': return CALL(&data, UINT64_MAX, UINT64_MAX) != 1;
        }
    }
    for (size_t marker = 0; marker <= sizeof bytes; ++marker) {
        if (marker < sizeof bytes) bytes[marker] = 255;
        for (size_t start = 0; start < sizeof bytes; ++start) {
            for (size_t end = start; end < sizeof bytes; ++end) {
                uint64_t expected = 1;
                for (size_t i = start; end - i >= 4; i += 4) {
                    expected = expected * 31 + bytes[i] + bytes[i + OFFSET];
                    if (bytes[i] == 255) break;
                }
                if (CALL(&data, start, end) != expected) return 1;
            }
        }
        if (marker < sizeof bytes) bytes[marker] = (uint8_t)marker;
    }
    return 0;
}
