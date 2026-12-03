/* The queried slice ends exactly at the allocation boundary. This gives ASan
 * visibility into tail overreads at every alignment and block size. */
struct specimen { uint8_t bytes[4], size, valid; };
static const struct specimen sequences[] = {
    {{0x7f},1,1}, {{0x80},1,0}, {{0xbf},1,0}, {{0xff},1,0},
    {{0xc2,0x80},2,1}, {{0xdf,0xbf},2,1}, {{0xc0,0x80},2,0}, {{0xc1,0xbf},2,0},
    {{0xe0,0xa0,0x80},3,1}, {{0xe0,0x9f,0xbf},3,0}, {{0xed,0x9f,0xbf},3,1},
    {{0xed,0xa0,0x80},3,0}, {{0xee,0x80,0x80},3,1}, {{0xef,0xbf,0xbf},3,1},
    {{0xf0,0x8f,0xbf,0xbf},4,0}, {{0xf0,0x90,0x80,0x80},4,1},
    {{0xf4,0x8f,0xbf,0xbf},4,1}, {{0xf4,0x90,0x80,0x80},4,0}, {{0xf5,0x80,0x80,0x80},4,0}
};

int main(void) {
    if (!mk_utf8_valid(NULL,0)) return 1;
    for (size_t n = 0; n <= 144; ++n) for (size_t offset = 0; offset < 16; ++offset) {
        uint8_t *allocation = malloc(1 + n + offset);
        if (!allocation) return 2;
        uint8_t *data = allocation + 1 + offset;
        memset(data,'x',n);
        if (!mk_utf8_valid(data,n)) return 3;
        for (size_t i = 0; i < sizeof(sequences) / sizeof(sequences[0]); ++i) {
            struct specimen sample = sequences[i];
            for (size_t leave = 0; leave <= 4; ++leave) {
                if (leave > n) continue;
                size_t used = sample.size < leave ? sample.size : leave;
                memcpy(data+n-leave,sample.bytes,used);
                int expected = !used || (sample.valid && used == sample.size);
                if (mk_utf8_valid(data,n) != expected) {
                    fprintf(stderr, "span %zu offset %zu specimen %zu suffix %zu\n", n, offset, i, leave);
                    return 4;
                }
                memset(data+n-leave,'x',used);
            }
        }
        free(allocation);
    }
    return 0;
}
