int main(int argc, char **argv) {
    uint8_t tiny[] = {129, 129, 129, 129, 129};
    mk_slice_uint8_t short_data = {tiny, 5}, empty = {NULL, 0};
    if (argc > 1) {
        if (argv[1][0] == 's') return FIND(&short_data, 8, 9, 129) != 9;
        return FIND(&short_data, 0, 65, 129) != 65;
    }
    if (FIND(&empty, 0, 0, 255) != 0 || LINE(&empty, UINT64_MAX) != UINT64_MAX) return 1;
    // An out-of-domain end still reaches every earlier valid early return.
    for (size_t at = 0; at < 5; ++at) {
        tiny[at] ^= 1;
        if (FIND(&short_data, 0, 65, 129) != at) return 2;
        tiny[at] ^= 1;
    }
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *guard = mmap(NULL, 3*page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (guard == MAP_FAILED || mprotect(guard+page, page, PROT_READ|PROT_WRITE)) return 3;
    const uint8_t pads[] = {0, 0x7f, 0x80, 129, 255};
    for (size_t n = 0; n <= 139; ++n) {
        // The first inaccessible byte is exactly one past the slice's end.
        uint8_t *p = guard+2*page-n;
        mk_slice_uint8_t d = {p,n};
        for (unsigned which=0; which<sizeof pads; ++which) {
            uint8_t pad=pads[which]; memset(p,pad,n);
            for (size_t hit=0; hit<=n; ++hit) {
                if (hit<n) p[hit] ^= (uint8_t)(1U << (hit&7));
                const size_t starts[] = {0,1,7,16,n,n+1};
                for (unsigned j=0;j<sizeof starts/sizeof starts[0];++j) {
                    size_t start=starts[j];
                    size_t want=start>n ? start : hit>=start ? hit : n;
                    if (FIND(&d,start,n,pad)!=want) return 4;
                    if (pad==129 && LINE(&d,start)!=want+(want<n)) return 5;
                }
                if (hit<n) p[hit]=pad;
            }
        }
    }
    return munmap(guard,3*page)!=0;
}
