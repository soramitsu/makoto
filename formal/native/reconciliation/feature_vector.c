
enum { N = 258, WIDTH = 259 };
_Static_assert(sizeof reg / sizeof reg[0] == N && sizeof feat / sizeof feat[0] == N, "features");

static bool valid(const bool *base) {
    return !have_exception && base && zFeatureImpl.len == WIDTH && zFeatureImpl.data == base;
}

/* The record contains the register and vector images at initialization,
   all 258 lookups and the FlagM and FlagM2 helper replies, in that order. */
static int observe(bool invert) {
    const bool *base = zFeatureImpl.data;
    if (!valid(base)) return 1;
    unsigned char row[N+WIDTH+N+2];
    for (int i=0; i<N; ++i) row[i] = *reg[i];
    for (int i=0; i<WIDTH; ++i) row[N+i] = base[i];
    if (invert) {
        for (int i=0; i<N; ++i) *reg[i] = !*reg[i];
    }
    for (int i=0; i<N; ++i) {
        row[N+WIDTH+i] = zIsFeatureImplemented(feat[i]);
        if (!valid(base)) return 2;
    }
    row[2*N+WIDTH] = zHaveFlagManipulateExt(UNIT);
    row[2*N+WIDTH+1] = zHaveFlagFormatExt(UNIT);
    if (!valid(base)) return 3;
    for (int i=0; i<WIDTH; ++i) if (base[i] != row[N+i]) return 4;
    for (int i=0; i<N; ++i) if (*reg[i] != (row[i] != invert)) return 5;
    return fwrite(row,1,sizeof row,stdout) != sizeof row;
}

int main(void) {
    model_init();
    for (int i=0; i<N; ++i) if (znum_of_Feature(feat[i]) != i) return 10;
    if (observe(false)) return 11;
    if (z__InitSystem(UNIT) != UNIT || observe(false)) return 12;
    unsigned char input[WIDTH];
    for (;;) {
        size_t n = fread(input,1,sizeof input,stdin);
        if (!n && feof(stdin)) break;
        if (n != WIDTH) return 13;
        bool *base = zFeatureImpl.data;
        if (!valid(base)) return 14;
        for (int i=0; i<N; ++i) {
            *reg[i] = input[i];
            base[i] = !input[i];
        }
        base[N] = input[N];
        if (zInitFeatureImpl(UNIT) != UNIT || !valid(base)) return 15;
        if (observe(true)) return 16;
    }
    model_fini();
    return fflush(stdout) != 0;
}
