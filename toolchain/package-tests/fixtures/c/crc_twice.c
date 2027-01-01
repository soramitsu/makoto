static uint8_t data[5] = {0,0,0,0,99};
static void dump(void) {
    fwrite(data, 1, sizeof data, stdout);
    fputc(hits, stdout);
}
int main(void) {
    uint8_t input[] = {0,7,8};
    mk_slice_uint8_t src = {input,3}, out = {data,4};
    if (atexit(dump)) abort();
    uint64_t crc = fn_both(&src, &out, DIVISOR);
    return crc != mk_crc64_xz(data,4);
}
