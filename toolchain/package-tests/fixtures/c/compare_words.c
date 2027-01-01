static uint8_t *guarded(size_t page) {
    uint8_t *p=mmap(NULL,3*page,PROT_NONE,MAP_ANONYMOUS|MAP_PRIVATE,-1,0);
    return p!=MAP_FAILED && !mprotect(p+page,page,PROT_READ|PROT_WRITE) ? p : NULL;
}
int main(int argc, char **argv) {
    typedef WORD T;
    T sm[]={1,2,3,4}, other[]={1,3,3,4};
    mk_slice_WORD a={sm,2}, b={other,2}, empty={NULL,0};
    if (argc > 1) {
        switch(argv[1][0]) {
            case 'l': a.len=1; break;
            case 'r': b.len=1; break;
            case 'o': return CALL(&a,&b,(mk_s0){UINT64_MAX},1,3)!=EXPECTED(1,3);
        }
        return CALL(&a,&b,(mk_s0){0},0,4)!=EXPECTED(1,4);
    }
    // An earlier difference must return before a later invalid subscript.
    if (CALL(&a,&b,(mk_s0){0},0,64)!=EXPECTED(1,64)) return 1;
    if (CALL(&empty,&empty,(mk_s0){UINT64_MAX},9,8)!=9) return 2;
    size_t pg=(size_t)sysconf(_SC_PAGESIZE);
    uint8_t *g1=guarded(pg), *g2=guarded(pg);
    if (!g1 || !g2) return 3;
    for(size_t n=0;n<=95;++n) {
        for(size_t offset=0;offset<=2;++offset) {
            T *x=(T*)(g1+2*pg)-n-offset;
            T *y=(T*)(g2+2*pg)-n;
            mk_slice_WORD xx={x,n+offset}, yy={y,n};
            for(size_t j=0;j<n;++j) x[j+offset]=y[j]=(T)(UINT64_C(0xabf0416e892a3567)+j);
            for(size_t hit=0;hit<=n;++hit) {
                size_t hit2=hit+11;
                if(hit<n)y[hit]^=(T)(UINT64_C(1)<<(hit%(8*sizeof(T))));
                if(hit2<n)y[hit2]^=(T)(UINT64_C(1)<<(hit2%(8*sizeof(T))));
                size_t starts[]={0,1,7,15,33,n,n+1};
                for(size_t k=0;k<sizeof starts/sizeof starts[0];++k) {
                    size_t i=starts[k],want=i;
                    while(want<n && x[offset+want]==y[want])++want;
                    if(CALL(&xx,&yy,(mk_s0){offset},i,n)!=EXPECTED(want,n))return 4;
                }
                if(hit<n)y[hit]=x[offset+hit];
                if(hit2<n)y[hit2]=x[offset+hit2];
            }
        }
    }
    a.len=b.len=4;
    // Both streams may refer to the same storage at the foreign interface.
    if(CALL(&a,&a,(mk_s0){0},0,4)!=4) return 5;
    if(CALL(&a,&a,(mk_s0){1},0,3)!=EXPECTED(0,3)) return 6;
    return munmap(g1,3*pg) || munmap(g2,3*pg);
}
