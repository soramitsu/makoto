int main(int argc, char **argv) {
    uint8_t values[258];
    mk_slice_uint8_t data={values,sizeof values};
    for (unsigned i=0;i<sizeof values;++i) values[i]=(uint8_t)(37*i+41);
    if (argc>1) {
        const int bounds=argv[1][0]=='b', group=argv[1][0]=='g';
        uint64_t seed;
        if (group) {
            for (unsigned i=0;i<sizeof values;++i) values[i]=1;
            seed=UINT64_MAX-199;
        } else {
            data.len=3; values[0]=values[1]=values[2]=1;
            seed=bounds?UINT64_MAX-3:UINT64_MAX;
        }
        unsigned end=group?258:20;
        return SUM(&data,0,end,seed)!=(uint64_t)(seed+end);
    }
    mk_slice_uint8_t empty={NULL,0};
    if (SUM(&empty,0,0,UINT64_MAX)!=UINT64_MAX) return 1;
    for (size_t n=0;n<=257;++n) {
        for (size_t offset=0;offset<2;++offset) {
            mk_slice_uint8_t d={values+offset,n};
            const size_t starts[]={0,1,7,127,n,n+1};
            for (unsigned k=0;k<sizeof starts/sizeof starts[0];++k) {
                size_t start=starts[k]; uint64_t expected=0;
                for (size_t i=start;i<n;++i) expected+=d.data[i];
                if (SUM(&d,start,n,31)!=expected+31 || SUM(&d,start,n,UINT64_MAX-expected)!=UINT64_MAX) return 2;
            }
        }
    }
    return 0;
}
