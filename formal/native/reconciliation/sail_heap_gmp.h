/* Private hooks for the cycle-count resize. Record the caller and
 * numeric addresses before realloc invalidates the old pointer. */
#include <dlfcn.h>
extern void *(*__gmp_reallocate_func)(void *, size_t, size_t);
static uint64_t callsite[12];

static void enter_gmp(void *caller, void *old, size_t bytes, size_t requested) {
    ensure(!callsite[0], "repeated cycle resize");
    callsite[0] = (uintptr_t)caller;
    callsite[1] = (uintptr_t)&__gmp_reallocate_func;
    callsite[2] = (uintptr_t)__gmp_reallocate_func;
    callsite[3] = (uintptr_t)z__cycle_count;
    callsite[4] = (uintptr_t)old;
    callsite[5] = bytes;
    callsite[6] = requested;
}
static void write_gmp(void) {
    Dl_info info;
    ensure(callsite[0] && dladdr((void *)callsite[0], &info) &&
           info.dli_saddr == (void *)_mpz_realloc, "different GMP caller");
    callsite[8] = (uintptr_t)info.dli_fbase;
    callsite[9] = (uintptr_t)info.dli_saddr;
    callsite[10] = (uintptr_t)z__cycle_count->_mp_d;
    callsite[11] = (uint64_t)z__cycle_count->_mp_alloc;
    FILE *file = fopen("gmp.bin","wbx");
    ensure(file && fwrite(callsite,sizeof(callsite),1,file)==1 &&
           fwrite(info.dli_saddr,4,36,file)==36 && !fclose(file), "GMP trace output");
}
