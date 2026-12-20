/* Isolated first-step observer. Include the exact heap monitor in this
 * translation unit to inspect its table without exporting extra APIs.
 * The resize callback observes allocator epochs, never GMP internals.
 * In particular the replacement header is not valid yet at CLAIM.
 */
#define sail_heap_bits monitored_bits
#include "sail_heap.c"
#undef sail_heap_bits

void original_add(sail_int *, const sail_int, const sail_int);
void original_sub(sail_int *, const sail_int, const sail_int);
void original_copy(sail_int *, const sail_int);
void original_slice(lbits *, const sail_int, const sail_int, const sail_int);

enum event { BEGIN, SLICE, ADD, SUB, COPY_INT, UPDATE, RELEASE, CLAIM, PUBLISH, END, PHYSICAL };
static uint64_t logbook[128][8];
static size_t events;
static bool observing, updating;

/* Tag, lifetime, capacity in bytes, signed limb count, value, argument,
 * cumulative guarded vector indices and lbits headers. The values reached
 * here have at most one significant limb. No unused limb is read. */
static void emit(enum event op, uint64_t id, size_t bytes, int used,
                 uint64_t low, uint64_t operand) {
    ensure(events < 128, "epoch log limit");
    uint64_t record[] = {op,id,bytes,(uint64_t)used,low,operand,indices,headers};
    memcpy(logbook[events++], record, sizeof(record));
}
static void measure(enum event op, mpz_srcptr p, uint64_t operand) {
    value(p);
    ensure(p->_mp_size == 0 || p->_mp_size == 1, "first-step magnitude");
    size_t bytes = (size_t)p->_mp_alloc * sizeof(mp_limb_t);
    uint64_t id = 0;
    if (bytes) {
        limbs_extent(p->_mp_d, bytes);
        id = lookup(p->_mp_d)->birth;
    }
    emit(op,id,bytes,p->_mp_size,p->_mp_size ? p->_mp_d[0] : 0,operand);
}

static void *watched_resize(void *ptr, size_t old, size_t size) {
    if (!observing || !lookup(ptr)->watched) return limbs_resize(ptr,old,size);
    ensure(updating && ptr==z__cycle_count->_mp_d, "other watched resize");
    measure(RELEASE,z__cycle_count,size);
    void *fresh = limbs_resize(ptr,old,size);
    limbs_extent(fresh,size);
    emit(CLAIM,lookup(fresh)->birth,size,0,0,old);
    return fresh;
}
void epoch_install(void) {
    mp_set_memory_functions(limbs_alloc,watched_resize,limbs_free);
}
void epoch_begin(void) {
    observing = true;
    measure(BEGIN,z__cycle_count,0);
}
void epoch_end(void) {
    measure(END,z__cycle_count,0);
    observing = false;
    FILE *file = fopen("epoch.bin","wbx");
    ensure(file && fwrite(logbook,sizeof(*logbook),events,file)==events && !fclose(file),
           "epoch output");
}

void *sail_heap_bits(void *ptr, int init) {
    void *p = monitored_bits(ptr,init);
    if (observing && ptr==zPhysicalCount.bits) {
        ensure(!init, "physical count reinitialization");
        measure(PHYSICAL,p,lookup(ptr)->birth);
    }
    return p;
}

void get_slice_int(lbits *dst, const sail_int len, const sail_int n, const sail_int start) {
    if (observing && n==z__cycle_count) {
        ensure(mpz_cmp_ui(start,0)==0 && mpz_fits_ulong_p(len), "unexpected slice");
        measure(SLICE,n,mpz_get_ui(len));
    }
    original_slice(dst,len,n,start);
}
void add_int(sail_int *dst, const sail_int a, const sail_int b) {
    if (!observing || a!=z__cycle_count) {
        ensure(!observing || (*dst!=z__cycle_count && b!=z__cycle_count), "unexpected add");
        original_add(dst,a,b);
        return;
    }
    ensure(!updating && mpz_fits_ulong_p(b), "unexpected cycle operand");
    updating = *dst==z__cycle_count;
    measure(updating ? UPDATE : ADD,a,mpz_get_ui(b));
    original_add(dst,a,b);
    if (updating) {
        measure(PUBLISH,*dst,0);
        updating = false;
    }
}
void sub_int(sail_int *dst, const sail_int a, const sail_int b) {
    ensure(!observing || (*dst!=z__cycle_count && b!=z__cycle_count), "unexpected subtraction");
    if (observing && a==z__cycle_count) {
        ensure(mpz_fits_ulong_p(b), "unexpected subtrahend");
        measure(SUB,a,mpz_get_ui(b));
    }
    original_sub(dst,a,b);
}
void copy_sail_int(sail_int *dst, const sail_int n) {
    ensure(!observing || *dst!=z__cycle_count, "unexpected cycle copy");
    if (observing && n==z__cycle_count) measure(COPY_INT,n,0);
    original_copy(dst,n);
}
