/* Single-threaded, one-boot monitor. Trust the generated C and the allocator
 * for object provenance and disjoint live allocations. We additionally
 * compare all reachable extents numerically, including static roots, and
 * check live epochs on each transition. Zero-capacity GMP limbs are not
 * dereferenced. Their implementation's shared sentinel owns no bytes.
 * Runtime and vector helper dereferences are instrumented separately.
 */
#include "sail.h"
#include "sail_heap.h"
#include <string.h>
#include <limits.h>
#include <stdint.h>

enum { ROOTS = 1391, MAX_ROWS = 32768, SLOTS = 1 << 21 };
enum { STATIC, VECTOR, HEADER, LIMBS };
_Static_assert(sizeof(size_t)==8 && sizeof(uintptr_t)==8 && GMP_NUMB_BITS==64, "LP64 GMP");
_Static_assert(CHAR_BIT==8 && sizeof(mp_limb_t)==8 && sizeof(int)==4 &&
               _Generic(((__mpz_struct *)0)->_mp_alloc, int: 1, default: 0) &&
               _Generic(((__mpz_struct *)0)->_mp_size, int: 1, default: 0), "GMP integer ABI");
_Static_assert(sizeof(mpz_t)==16 && sizeof(lbits)==16, "GMP header shape");
static FILE *output;
static uint64_t samples, serial=ROOTS, live, peak, snapshots, indices, headers, borrows,
                allocations, resizes, retirements, changes, steps_with_changes;
static void *borrowed;
static int changed;

static void ensure(int valid, const char *why) {
    if (!valid) {
        fprintf(stderr,"Sail heap: %s at sample %llu\n",why,(unsigned long long)samples);
        exit(1);
    }
}

/* The table stores requested lengths, independent of heap size classes.
 * Deletion closes probe chains. The monotone birth number is refreshed
 * even for a successful in-place realloc. */
struct block { uintptr_t base; size_t size; uint64_t birth; unsigned watched, gmp; };
static struct block blocks[SLOTS];

static size_t home(uintptr_t addr) {
    return (addr * UINT64_C(11400714819323198485)) >> (64-21);
}
static size_t locate(const void *ptr) {
    uintptr_t base=(uintptr_t)ptr;
    size_t k=home(base);
    while (blocks[k].base && blocks[k].base!=base) k=(k+1)&(SLOTS-1);
    return k;
}
static struct block *lookup(const void *ptr) {
    struct block *b=&blocks[locate(ptr)];
    ensure(b->base!=0,"unknown or retired allocation");
    return b;
}
static void *remember(void *ptr, size_t size, unsigned gmp) {
    ensure(live<SLOTS-1 && serial<UINT64_MAX && ptr && size<=UINTPTR_MAX-(uintptr_t)ptr,
           "allocation limit");
    struct block *b=&blocks[locate(ptr)];
    ensure(!b->base,"repeated live allocation");
    *b=(struct block){(uintptr_t)ptr,size,++serial,0,gmp};
    if (++live>peak) peak=live;
    return ptr;
}
static void forget(void *ptr) {
    size_t gap=locate(ptr);
    ensure(blocks[gap].base!=0 && live,"untracked free");
    if (blocks[gap].watched) {changed=1; changes++;}
    live--;
    for (size_t j=(gap+1)&(SLOTS-1); blocks[j].base; j=(j+1)&(SLOTS-1)) {
        size_t base=home(blocks[j].base);
        if (((gap-base)&(SLOTS-1))<((j-base)&(SLOTS-1))) {
            blocks[gap]=blocks[j];
            gap=j;
        }
    }
    blocks[gap]=(struct block){0};
}
void *sail_heap_alloc(size_t size) {
    allocations++;
    return remember(malloc(size),size,0);
}
void *sail_heap_calloc(size_t count,size_t size) {
    ensure(!count || size<=SIZE_MAX/count,"calloc overflow");
    allocations++;
    return remember(calloc(count,size),count*size,0);
}
void sail_heap_free(void *ptr) {
    if (ptr) {
        retirements++;
        forget(ptr);
        free(ptr);
    }
}
static void *resize(void *ptr, size_t size, unsigned gmp) {
    ensure(size>0,"empty realloc");
    resizes++;
    forget(ptr);
    return remember(realloc(ptr,size),size,gmp);
}
void *sail_heap_realloc(void *ptr, size_t size) {
    return ptr ? resize(ptr,size,0) : sail_heap_alloc(size);
}
static void *limbs_alloc(size_t size) {
    allocations++;
    return remember(malloc(size),size,1);
}
static void limbs_extent(const void *ptr, size_t size) {
    struct block *b=lookup(ptr);
    ensure(b->gmp && b->size==size,"GMP allocation size");
}
static void limbs_free(void *ptr, size_t size) {
    limbs_extent(ptr,size);
    sail_heap_free(ptr);
}
static void *limbs_resize(void *ptr, size_t old, size_t size) {
    limbs_extent(ptr,old);
    return resize(ptr,size,1);
}
void sail_heap_install(void) {
    ensure(!serial || (serial==ROOTS && !output && !samples),"late install");
    mp_set_memory_functions(limbs_alloc,limbs_resize,limbs_free);
}

size_t sail_heap_index(const void *ptr,size_t len,size_t width,size_t index) {
    struct block *b=lookup(ptr);
    ensure(!b->gmp && width && len<=SIZE_MAX/width && len*width==b->size && index<len,
           "vector index or extent");
    indices++;
    return index;
}
void sail_heap_stack(void *addr) {
    ensure((!borrowed)!=(!addr),"borrow interval");
    borrowed=addr;
    if (addr) borrows++;
}
static void value(mpz_srcptr p) {
    ensure(p->_mp_alloc>=0 && p->_mp_size<=p->_mp_alloc && p->_mp_size>=-p->_mp_alloc,
           "integer used length");
}
void *sail_heap_bits(void *ptr,int init) {
    if (!borrowed || ptr!=borrowed) {
        struct block *b=lookup(ptr);
        ensure(!b->gmp && b->size==sizeof(mpz_t) && (uintptr_t)ptr%_Alignof(mpz_t)==0,
               "bits header");
    }
    if (!init) {
        mpz_srcptr p=ptr;
        value(p);
        if (p->_mp_alloc) limbs_extent(p->_mp_d,(size_t)p->_mp_alloc*sizeof(mp_limb_t));
    }
    headers++;
    return ptr;
}

/* One-based row indices identify parents in the current forest. The first
 * ROOTS rows are the sorted register bank. Headers inside vectors live in
 * the vector allocation and never claim a second extent for those bytes. */
struct row { uint64_t root,kind,parent,id,base,size,align,used,length; };
_Static_assert(sizeof(struct row)==9*8, "wire layout");
static struct row rows[MAX_ROWS], ordered[MAX_ROWS];
static size_t nrows, words, integers;
struct word_watch { const void *where; size_t bytes; unsigned char value[16]; };
struct int_watch { mpz_srcptr p; const mp_limb_t *data; int capacity; };
static struct word_watch watch[MAX_ROWS];
static struct int_watch active[MAX_ROWS];

static void watch_bytes(const void *where, size_t bytes) {
    ensure(words<MAX_ROWS && bytes<=16,"word monitor bound");
    watch[words]=(struct word_watch){.where=where,.bytes=bytes};
    memcpy(watch[words++].value,where,bytes);
}
static __attribute__((noinline)) void add_root(size_t root,const void *addr,size_t len,size_t align) {
    ensure(root==nrows && root<ROOTS,"register order");
    rows[nrows++]=(struct row){root,STATIC,0,root+1,(uintptr_t)addr,len,align,(uintptr_t)addr,len};
}
static size_t add(size_t root,unsigned kind,size_t parent,const void *addr,size_t len,size_t align) {
    struct block *b=lookup(addr);
    ensure(nrows<MAX_ROWS && parent>0 && parent<=nrows && rows[parent-1].root==root,"parent");
    ensure(!b->watched,"shared indirect storage");
    ensure(len>0 && len==b->size && b->gmp==(kind==LIMBS) && (uintptr_t)addr%align==0,
           "indirect address or extent");
    b->watched=1;
    rows[nrows++]=(struct row){root,kind,parent,b->birth,b->base,b->size,align,(uintptr_t)addr,len};
    return nrows;
}
static void integer(size_t root,size_t parent,mpz_srcptr p) {
    value(p);
    ensure(integers<MAX_ROWS,"integer monitor bound");
    active[integers++]=(struct int_watch){p,p->_mp_d,p->_mp_alloc};
    if (p->_mp_alloc)
        add(root,LIMBS,parent,p->_mp_d,(size_t)p->_mp_alloc*sizeof(mp_limb_t),_Alignof(mp_limb_t));
}
static void long_bits(size_t root,size_t parent,const lbits *p) {
    watch_bytes(&p->bits,sizeof(p->bits));
    size_t header=add(root,HEADER,parent,p->bits,sizeof(mpz_t),_Alignof(mpz_t));
    integer(root,header,*p->bits);
}
static void option(size_t root,const void *kind,const lbits *payload) {
    unsigned tag;
    memcpy(&tag,kind,sizeof(tag));
    ensure(tag<=1,"option tag");
    watch_bytes(kind,sizeof(tag));
    if (tag) long_bits(root,root+1,payload);
}
static size_t vector(size_t root,const void *header,size_t len,const void *ptr,size_t width,size_t align) {
    watch_bytes(header,16);
    if (!len) {ensure(ptr==NULL,"empty allocated vector");return 0;}
    ensure(width && len<=SIZE_MAX/width,"vector width");
    return add(root,VECTOR,root+1,ptr,len*width,align);
}
#define VECTOR_CALL(root,v) vector(root,&(v),(v).len,(v).data,sizeof(*(v).data),__alignof__(*(v).data))
#define VECTOR_PLAIN(root,v) (void)VECTOR_CALL(root,v)
#define VECTOR_INT(root,v) do { size_t parent=VECTOR_CALL(root,v); \
    for (size_t j=0;j<(v).len;j++) integer(root,parent,(v).data[j]); } while (0)
#define VECTOR_BITS(root,v) do { size_t parent=VECTOR_CALL(root,v); \
    for (size_t j=0;j<(v).len;j++) long_bits(root,parent,&(v).data[j]); } while (0)
#include "sail_heap_data.h"

static int by_address(const void *a,const void *b) {
    const struct row *x=a,*y=b;
    return (x->base>y->base)-(x->base<y->base);
}
static void write_words(const void *p,size_t n) {
    ensure(fwrite(p,sizeof(uint64_t),n,output)==n,"short output");
}
static void snapshot_heap(void) {
    /* Clear old ownership only on the very same lifetime. Release or
     * replacement can occur during a step before we reconstruct its end. */
    for (size_t j=ROOTS;j<nrows;j++) {
        struct block *b=&blocks[locate((void *)(uintptr_t)rows[j].base)];
        if (b->birth==rows[j].id) b->watched=0;
    }
    nrows=ROOTS;
    integers=words=0;
    descendants();
    memcpy(ordered,rows,nrows*sizeof(*rows));
    qsort(ordered,nrows,sizeof(*ordered),by_address);
    uintptr_t end=1;
    for (size_t i=0;i<nrows;i++) {
        struct row r=ordered[i];
        ensure(end<=r.base && r.base%r.align==0 && r.size && r.size<=UINTPTR_MAX-r.base,
               "overlap or wrapping extent");
        end=r.base+r.size;
    }
    uint64_t prefix[]={samples,nrows};
    write_words(prefix,2);
    write_words(rows,9*nrows);
    ensure(!fflush(output),"heap snapshot flush");
    snapshots++;
    changed=0;
}
void sail_heap_open(void) {
    ensure(!samples && !output && !borrowed,"boot state");
    output=fopen("heap.bin","wbx");
    ensure(output!=NULL,"cannot create heap.bin");
    roots();
    ensure(nrows==ROOTS,"incomplete static roots");
    snapshot_heap();
    samples++;
}
static int same_layout(void) {
    if (changed) return 0;
    for (size_t i=0;i<words;i++) {
        const struct word_watch *w=&watch[i];
        if (memcmp(w->where,w->value,w->bytes)) return 0;
    }
    for (size_t i=0;i<integers;i++) {
        const struct int_watch *w=&active[i];
        const __mpz_struct *p=w->p;
        value(p);
        if (p->_mp_alloc!=w->capacity || p->_mp_d!=w->data) return 0;
    }
    return 1;
}
void sail_heap_step(void) {
    ensure(output && !borrowed && samples<20069980,"step state");
    if (!same_layout()) {
        steps_with_changes+=changed;
        snapshot_heap();
    }
    samples++;
}
void sail_heap_close(void) {
    ensure(output && samples>1 && !borrowed && same_layout(),"final state");
    uint64_t footer[]={samples,0};
    write_words(footer,2);
    ensure(!fclose(output),"heap close");
    output=fopen("heap-counts.bin","wbx");
    ensure(output!=NULL,"cannot create heap-counts.bin");
    uint64_t counts[]={samples,snapshots,allocations,resizes,retirements,peak,live,indices,headers,
                       borrows,changes,steps_with_changes};
    write_words(counts,sizeof(counts)/8);
    ensure(!fclose(output),"heap counter close");
    output=NULL;
}
