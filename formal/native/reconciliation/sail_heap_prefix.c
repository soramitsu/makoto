/* Run one uninterrupted entry segment in a private copy of the pinned
 * step observer. Keep the allocation table alive across all 96 steps. */
#include "sail_heap.c"

/* The first-step build renames these four helpers. This probe needs no
 * arithmetic interposition, so pass their original arguments through. */
void original_add(sail_int *, const sail_int, const sail_int);
void original_sub(sail_int *, const sail_int, const sail_int);
void original_copy(sail_int *, const sail_int);
void original_slice(lbits *, const sail_int, const sail_int, const sail_int);
void add_int(sail_int *dst, const sail_int a, const sail_int b) { original_add(dst,a,b); }
void sub_int(sail_int *dst, const sail_int a, const sail_int b) { original_sub(dst,a,b); }
void copy_sail_int(sail_int *dst, const sail_int a) { original_copy(dst,a); }
void get_slice_int(lbits *dst, const sail_int len, const sail_int n, const sail_int start) {
    original_slice(dst,len,n,start);
}
void epoch_install(void) {}

enum { PREFIX_STEPS = 96 };
static uint64_t cuts[PREFIX_STEPS][5];
static size_t completed;

void epoch_begin(void) {
    ensure(completed<PREFIX_STEPS && !borrowed && !inside_resize, "bad prefix start");
    if (!completed) begin_transient();
    cuts[completed][0]=action_count;
}
void epoch_end(void) {
    ensure(during_step && !borrowed && !inside_resize, "incomplete model step");
    cuts[completed][1]=action_count;
}
void prefix_save(uint64_t pc, const unsigned char *fetch) {
    uint32_t word;
    memcpy(&word,fetch,sizeof(word));
    cuts[completed][2]=action_count;
    cuts[completed][3]=pc;
    cuts[completed][4]=word;
    completed++;
}
void prefix_finish(void) {
    ensure(completed==PREFIX_STEPS && !borrowed && !inside_resize, "bad prefix end");
    end_transient();
    FILE *f=fopen("cuts.bin","wbx");
    ensure(f && fwrite(cuts,sizeof(cuts),1,f)==1 && !fclose(f),"prefix cuts");
}
