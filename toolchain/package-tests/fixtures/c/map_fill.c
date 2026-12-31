static uint16_t words[] = {7,65535,11,20};
static void dump(void) {
    for (size_t i=0; i<4; ++i) printf("%u ", (unsigned)words[i]);
}
int main(int argc, char **argv) {
    if (argc > 1) {
        mk_slice_uint16_t data = {words,4};
        atexit(dump);
        (void)CHECKED(&data,0,4,0,0);
        return 0;
    }
    for (size_t low=0; low<=4; ++low) for (size_t high=0; high<=8; ++high) {
        size_t n = high > low ? high-low : 0;
        for (size_t dst=0; dst<=8; ++dst) for (size_t src=0; src<=8; ++src) {
            uint8_t bytes[16], ref[16];
            for (size_t j=0; j<16; ++j) bytes[j]=ref[j]=(uint8_t)(243+17*j);
            mk_slice_uint8_t data = {bytes,16};
            size_t i=high;
            while(i>low) { --i; ref[dst+i] = (uint8_t)(ref[src+i]+191u) ^ 85u; }
            chunks=0;
            if (MAP(&data,low,high,dst,src)!=i || memcmp(bytes,ref,sizeof bytes)) return 1;
            size_t gap=dst>src?dst-src:src-dst;
            if (chunks!=(size_t)(n && (!gap || gap>=n))) return 2;
        }
        for (size_t dst=0; dst<=8; ++dst) {
            uint32_t words[16], ref[16], value=0x1234abcd;
            for (size_t j=0; j<16; ++j) words[j]=ref[j]=(uint32_t)j;
            mk_slice_uint32_t data={words,16};
            size_t i=high;
            while(i>low) { --i; ref[dst+i]=value; }
            chunks=0;
            if (FILL(&data,low,high,dst,value)!=i || memcmp(words,ref,sizeof words)) return 3;
            if (chunks!=(size_t)(n>0)) return 4;
        }
    }
    return 0;
}
