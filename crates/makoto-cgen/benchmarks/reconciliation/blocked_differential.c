/* Differential check of vector grouping against the emitted scalar fallback.
 * Include this file in the same translation unit as the specialized kernel. */
#include <assert.h>

static uint8_t kind[65536], flags[65536];
static uint64_t scheduled[65536], collected[65536], waived[65536];
static uint64_t count[65536], assessed[65536], fee[65536];
static uint64_t state = 0x856e2598b3e47d61ULL;
static unsigned tests;

static uint64_t draw(void) {
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return state;
}
static void fill(size_t rows) {
    for (size_t i=0; i<rows; i++) {
        uint64_t c=draw(), n=draw() | 1;
        if ((i & 7)==0) c=UINT64_MAX;
        kind[i]=draw() & 1;
        if (kind[i]) {
            scheduled[i]=collected[i]=fee[i]=c;
            count[i]=assessed[i]=n;
            waived[i]=0;
            flags[i]=(draw() & 240) | 11;
        } else {
            scheduled[i]=c;
            collected[i]=c >> 1;
            waived[i]=c-collected[i];
            assessed[i]=draw();
            fee[i]=draw();
            count[i]=0;
            flags[i]=(draw() & 248) | 4;
        }
    }
}
static void run(size_t n, int wrong, mk_s1 start) {
    mk_slice_uint8_t k={kind,n}, f={flags,n};
    mk_slice_uint64_t a[6]={{scheduled,n},{collected,n},{waived,n},{count,n},{assessed,n},{fee,n}};
    if (wrong==0) k.len++;
    if (wrong==7) f.len++;
    if (wrong>=1 && wrong<=6) a[wrong-1].len++;
    mk_s1 x=start,y=start;
    mk_s3 s=mk_fn7(&x,&k,a,a+1,a+2,a+3,a+4,a+5,&f);
    mk_s3 v=vector_batch(&y,&k,a,a+1,a+2,a+3,a+4,a+5,&f);
    _Static_assert(sizeof(mk_s1)==12*8, "unexpected padding");
    if (s.f0!=v.f0 || s.f1!=v.f1 || memcmp(&x,&y,sizeof x)!=0) {
        fprintf(stderr,"mismatch case %u, len %zu, scalar (%llu,%u), grouped (%llu,%u)\n",
                tests,n,(unsigned long long)s.f0,s.f1,(unsigned long long)v.f0,v.f1);
        abort();
    }
    ++tests;
}
int main(void) {
    mk_s1 zero={0};
    fill(65536);
    const unsigned edges[]={0,1,7,8,255,256,257,511,512,513,767,768,769,4096,65535,65536};
    for (size_t i=0;i<sizeof edges/sizeof *edges;i++)
        for(int bad=-1;bad<8;bad++) run(edges[i],bad,zero);
    for (unsigned i=0;i<769;i++) {
        uint8_t f=flags[i], k=kind[i];
        flags[i]^=4;
        run(769,-1,zero);
        flags[i]=f;
        kind[i]=255;
        run(769,-1,zero);
        kind[i]=k;
        uint64_t *cols[]={scheduled,collected,waived,count,assessed,fee};
        for (size_t j=0;j<6;j++) {
            cols[j][i]^=1ULL<<63;
            run(769,-1,zero);
            cols[j][i]^=1ULL<<63;
        }
    }
    for (unsigned i=0;i<256;i++) {
        uint8_t f=flags[i];
        for(unsigned b=0;b<256;b++) {
            flags[i]=b;
            run(256,-1,zero);
        }
        flags[i]=f;
    }
    for (unsigned i=0;i<1000;i++) {
        fill(1025);
        mk_s1 t={draw(),{draw(),draw()},{draw(),draw()},{draw(),draw()},
                 draw(),{draw(),draw()},{draw(),draw()}};
        run(1025,-1,t);
        t.f0=UINT64_MAX-(draw()%600);
        run(1025,-1,t);
        t.f0=0;
        t.f4=UINT64_MAX-(draw()%600);
        run(1025,-1,t);
        t.f4=0;
        mk_s0 *wide[]={&t.f1,&t.f2,&t.f3,&t.f5,&t.f6};
        for (size_t j=0;j<5;j++) {
            wide[j]->f0=UINT64_MAX-(draw()%300);
            run(1025,-1,t);
            wide[j]->f0=0;
        }
    }
    printf("%u scalar and grouped cases matched\n",tests);
    return 0;
}

