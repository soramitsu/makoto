int main(void) {
    mk_a65_uint32_t a = {0};
    uint32_t samples[64];
    mk_slice_uint32_t b = {samples,64};
    for (size_t j=0;j<64;++j) a.data[j+1]=samples[j]=UINT32_C(0x80000100)+(uint32_t)j;
    if (CALL(&a,&b,(mk_s0){1},1,64)!=64) return 1;
    for (size_t j=1;j<64;++j) {
        samples[j]^=UINT32_C(0x80000000);
        if (CALL(&a,&b,(mk_s0){1},1,64)!=j) return 2;
        samples[j]^=UINT32_C(0x80000000);
    }
    return 0;
}
