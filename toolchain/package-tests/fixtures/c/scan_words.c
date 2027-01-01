int main(int argc, char **argv) {
    (void)argv;
    typedef WORD T;
    mk_slice_WORD empty = {NULL,0};
    if (FIND(&empty,0,0,11) != 0 || LINE(&empty,UINT64_MAX) != UINT64_MAX) return 1;
    T short_data[] = {9,10,11};
    mk_slice_WORD tiny = {short_data,3};
    if (FIND(&tiny,0,91,10) != 1) return 2;
    if (argc > 1) return FIND(&tiny,2,91,10) != 4;
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *base = mmap(NULL,3*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if (base==MAP_FAILED || mprotect(base+page,page,PROT_READ|PROT_WRITE)) return 3;
    const unsigned bits = sizeof(T) * 8;
    const T needle = (T)UINT64_C(0x80112233fedcab11);
    for (size_t n=0; n<=125; ++n) {
        T *v = (T*)(base+2*page) - n;
        mk_slice_WORD data = {v,n};
        for (size_t hit=0; hit<=n; ++hit) {
            for (size_t j=0;j<n;++j) {
                v[j] = (j==hit || j==hit+9) ? needle : (T)(needle ^ (UINT64_C(1) << (j%bits)));
            }
            for (size_t start=0;start<=n+1;start+=3) {
                size_t want=start;
                while (want<n && v[want]!=needle) ++want;
                if (FIND(&data,start,n,needle) != want) return 4;
            }
            for (size_t j=0;j<n;++j) v[j]=(j==hit || j==hit+9) ? (T)(10 ^ (UINT64_C(1)<<(j%bits))) : (T)10;
            for (size_t start=0;start<=n+1;start+=3) {
                size_t want=start;
                while (want<n && v[want]==10) ++want;
                if (LINE(&data,start) != want+(want<n)) return 5;
            }
        }
    }
    return munmap(base,3*page)!=0;
}
