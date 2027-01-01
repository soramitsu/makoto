static uint8_t bytes[] = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,0xa5,0x5a};
static void dump(void) { (void)fwrite(bytes, 1, sizeof bytes, stdout); }
int main(void) {
    mk_slice_uint8_t data = {bytes, 16};
    if (atexit(dump) != 0) abort();
    (void)fn_transfer(&data, TEST_CALL_ARGS);
    return 0;
}
