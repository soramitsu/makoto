/* Independent bit-at-a-time MSB-first reference; check every prefix and
 * alignment at both dispatch boundaries and at the verified slice limit. */
static uint16_t reference_byte(uint16_t state, uint8_t byte) {
    state ^= (uint16_t)((uint32_t)byte << 8);
    for (unsigned i = 0; i < 8; ++i) {
        uint32_t shifted = (uint32_t)state << 1;
        state = (uint16_t)((state & 0x8000u) ? shifted ^ 0x1021u : shifted);
    }
    return state;
}
int main(void) {
    if (mk_crc16_ccitt(NULL, 0) != 0xffff || mk_crc16_ccitt((const uint8_t *)"123456789", 9) != 0x29b1) return 1;
    /* Check all 1,024 table entries, including the byte-lane order. */
    for (unsigned byte = 0; byte < 256; ++byte) {
        uint16_t state = reference_byte(0, (uint8_t)byte);
        for (size_t row = 0; row < 4; ++row) {
            if (mk_ccitt_table[row][byte] != state) return 2;
            state = reference_byte(state, 0);
        }
    }
    uint8_t *bytes = malloc(65535 + 16);
    if (!bytes) return 3;
    uint32_t random = 0x16cc17u;
    for (size_t i = 0; i < 65535 + 16; ++i) {
        random ^= random << 13;
        random ^= random >> 17;
        random ^= random << 5;
        bytes[i] = (uint8_t)random;
    }
    for (size_t offset = 0; offset < 16; ++offset) {
        const uint8_t *p = bytes + offset;
        uint16_t state = 0xffff;
        for (size_t n = 1; n <= 65535; ++n) {
            state = reference_byte(state, p[n - 1]);
            if ((n <= 512 || n % 4096 <= 1 || n == 65535) && mk_crc16_ccitt(p, n) != state) return 4;
        }
    }
    free(bytes);
    /* Exact allocations put ASan redzones on both ends of the input. */
    for (size_t n = 1; n <= 144; ++n) {
        uint8_t *p = malloc(n);
        if (!p) return 5;
        uint16_t state = 0xffff;
        for (size_t i = 0; i < n; ++i) {
            p[i] = (uint8_t)(n ^ i);
            state = reference_byte(state, p[i]);
        }
        if (mk_crc16_ccitt(p, n) != state) return 6;
        free(p);
    }
    return 0;
}
