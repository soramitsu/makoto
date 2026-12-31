int main(int argc, char **argv) {
    (void)argv;
    uint8_t bytes[195];
    mk_slice_uint8_t data = {bytes, sizeof bytes};
    if (argc > 1) return (int)CALL(&data, sizeof bytes - 1, sizeof bytes + 1);
    for (size_t base = 0; base < 5; ++base) {
        for (size_t hit = 0; hit <= sizeof bytes; ++hit) {
            for (size_t i = 0; i < sizeof bytes; ++i) bytes[i] = i == hit ? HIT : MISS;
            for (size_t end = base; end <= sizeof bytes; ++end) {
                uint64_t expected = 1;
                if (base <= hit && hit < end) expected = 31 + hit + 1;
                if (CALL(&data, base, end) != expected) return 1;
            }
        }
    }
    uint64_t expected = 1;
    for (size_t i = 0; i < sizeof bytes; ++i) {
        bytes[i] = i % 61 < 2 ? HIT : MISS;
        if (bytes[i] == HIT) expected = expected * 31 + i + 1;
    }
    if (CALL(&data, 0, sizeof bytes) != expected) return 2;
    return 0;
}
