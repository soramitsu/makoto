/* Included only in a qualification build. The sole body replacement
   records the actual arguments at entry to the execution function. */
static uint64_t wanted_d, wanted_n;
static unsigned invoked;
static uint8_t fields[7];

static unit capture_call(int64_t d, int64_t f, int64_t w, int64_t n,
                         enum zFPConvOp op, int64_t part,
                         enum zFPRounding rounding, bool u) {
    if (have_exception || invoked++ || d!=wanted_d || n!=wanted_n ||
        f<0 || f>128 || w<0 || w>64 || op<0 || op>4 || part<0 || part>1 ||
        rounding<0 || rounding>5) exit(31);
    fields[0]=1;
    fields[1]=f;
    fields[2]=w;
    fields[3]=op;
    fields[4]=part;
    fields[5]=rounding;
    fields[6]=u;
    return UNIT;
}
