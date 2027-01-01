#define EXERCISE(T,DESC,FWD,SLICE) do { \
    T data[41], expected[41]; SLICE bytes = {data, 41}; \
    for (size_t dst = 0; dst <= 5; ++dst) for (size_t src = 0; src <= 5; ++src) \
    for (size_t low = 0; low <= 4; ++low) for (size_t high = 0; high <= 36; ++high) { \
        size_t count = high > low ? high-low : 0; \
        for (int down = 0; down <= 1; ++down) { \
            for (size_t k = 0; k < 41; ++k) data[k] = expected[k] = (T)(0xaf1137u + k * 37u); \
            size_t i; \
            if (down) { for (i = high; i > low;) { --i; expected[dst+i] = expected[src+i]; } } \
            else { for (i = low; i < high; ++i) expected[dst+i] = expected[src+i]; } \
            moves = 0; \
            size_t stopped = down ? DESC(&bytes,low,high,dst,src) : FWD(&bytes,low,high,dst,src); \
            if (i != stopped || memcmp(data, expected, sizeof(data))) return 11; \
            size_t gap = dst > src ? dst-src : src-dst; \
            int safe_overlap = gap > 0 && gap < count && (down ? dst > src : dst < src); \
            if (moves != (size_t)safe_overlap) return 12; \
        } \
    } \
} while(0)

static uint8_t state[8] = {0,1,2,3,4,5,6,7};
static void report(void) { fwrite(state,1,sizeof(state),stdout); }
int main(int argc, char **argv) {
    if (argc > 1) {
        mk_slice_uint8_t data = {state,sizeof state};
        atexit(report);
        state[0] = 63;
        switch(argv[1][0]) {
        case 'd': BACK(&data,0,4,UINT64_MAX,0); break;
        case 'b': BACK(&data,0,8,0,2); break;
        case 'f': FRONT(&data,0,8,2,0); break;
        case 'r': FRONT(&data,0,8,0,2); break;
        }
        return 0;
    }
    EXERCISE(uint8_t, BACK, FRONT, mk_slice_uint8_t);
    EXERCISE(uint32_t, BACK32, FRONT32, mk_slice_uint32_t);
    mk_slice_uint8_t empty = {NULL,0};
    if (BACK(&empty,SIZE_MAX,SIZE_MAX,SIZE_MAX,SIZE_MAX) != SIZE_MAX) return 13;
    if (FRONT(&empty,1,0,SIZE_MAX,SIZE_MAX) != 1) return 14;
    return 0;
}
