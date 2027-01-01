// Signed Makoto integers have an unsigned C storage type. Decode using the
// corresponding native integer type so the scalar oracle uses ordinary C comparisons.
static ORDER_T decode(WORD raw) {
    ORDER_T result;
    memcpy(&result, &raw, sizeof result);
    return result;
}
int main(int argc, char **argv) {
    (void)argv;
    WORD small[] = {20,30,40};
    mk_slice_WORD tiny = {small,3}, empty = {NULL,0};
    if (FIND(&empty,UINT64_MAX,0,0) != UINT64_MAX || LINE(&empty,0) != 0) return 1;
    if (FIND(&tiny,0,95,30) != 0 || !ANY(&tiny,0,95,25)) return 2;
    if (argc > 1) return FIND(&tiny,2,95,20) != 95;
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *base = mmap(NULL,2*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if (base==MAP_FAILED || mprotect(base,page,PROT_READ|PROT_WRITE)) return 3;
    const WORD sign = (WORD)(UINT64_C(1) << (sizeof(WORD)*8-1));
    const WORD values[] = {0,1,9,10,11,sign-1,sign,sign+1,(WORD)-1,(WORD)-7};
    const size_t lengths[] = {0,1,7,15,16,17,31,32,33,63,64,65,129};
    for (size_t l=0;l<sizeof lengths / sizeof lengths[0];++l) {
        size_t n=lengths[l];
        WORD *p=(WORD*)(base+page)-n;
        mk_slice_WORD data={p,n};
        const size_t starts[]={0,1,13,n/2,n,n+1};
        const size_t hits[]={0,n/2,n ? n-1 : n,n};
        for (size_t a=0;a<sizeof values/sizeof values[0];++a)
        for (size_t h=0;h<sizeof hits/sizeof hits[0];++h) {
            for (size_t k=0;k<n;++k) p[k]=values[a];
            if (hits[h]<n) p[hits[h]]=~values[a];
            if (hits[h]+3<n) p[hits[h]+3]=~values[a];
            for (size_t j=0;j<sizeof starts/sizeof starts[0];++j) {
                size_t start=starts[j], line=start, end=j%2 ? n/2 : n, first=start;
                while (line<n && decode(p[line])<MARKER) ++line;
                while (first<end && decode(p[first])>10) ++first;
                if (LINE(&data,start)!=line+(line<n) || ATMOST(&data,start,end)!=first) return 4;
                for (size_t b=0;b<sizeof values/sizeof values[0];++b) {
                    size_t less=start, greater=start;
                    while (less<end && decode(p[less])>=decode(values[b])) ++less;
                    while (greater<end && decode(p[greater])<=decode(values[b])) ++greater;
                    if (FIND(&data,start,end,values[b])!=less ||
                        ANY(&data,start,end,values[b])!=(greater<end)) return 5;
                }
            }
        }
    }
    return munmap(base,2*page)!=0;
}
