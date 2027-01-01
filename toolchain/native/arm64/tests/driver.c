// Call every function of a program whose name starts with case_, with two
// arguments, and print the results and faults as interpret.c does. The
// script passes the addresses of the entry point and the functions, since
// functions are local symbols. This file replaces the runtime.
#include <pthread.h>
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

uint32_t mk_entry(void);
static jmp_buf back;

_Noreturn void mk_fault(uint32_t class, uint64_t position) {
    fflush(stdout);
    fprintf(stderr, "fault %u %llu\n", class, (unsigned long long)position);
    longjmp(back, 1);
}

// Leave nothing of the caller in the registers that a call may change.
static void clobber(void) {
    __asm__ volatile("mov x1, #-1\n mov x2, #-2\n mov x3, #-3\n mov x4, #-4\n mov x5, #-5\n mov x6, #-6\n"
                     "mov x7, #-7\n mov x8, #-8\n mov x9, #-9\n mov x10, #-10\n mov x11, #-11\n mov x12, #-12\n"
                     "mov x13, #-13\n mov x14, #-14\n mov x15, #-15\n mov x16, #-16\n mov x17, #-17\n"
                     "movi v0.16b, #255\n movi v1.16b, #255\n cmp x1, x1\n"
                     : : : "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14",
                     "x15", "x16", "x17", "v0", "v1", "cc");
}

void mk_print_int(int64_t n) { printf("%lld", (long long)n); clobber(); }
void mk_print_uint(uint64_t n) { printf("%llu", (unsigned long long)n); clobber(); }
void mk_print_bool(uint64_t b) { printf("%s", b == 1 ? "true" : b == 0 ? "false" : "neither"); clobber(); }
void mk_println(void) { putchar('\n'); clobber(); }
void mk_print_bytes(const uint8_t *data, uint64_t len) { fwrite(data, 1, len, stdout); clobber(); }
void mk_eprint_bytes(const uint8_t *data, uint64_t len) { fflush(stdout); fwrite(data, 1, len, stderr); clobber(); }
int64_t mk_read_byte(void) { return getchar(); }

// Call f(a, b) with 119 to 128 in x19 to x28. Store what they hold then in
// kept, and in the last word the distance of x29 from SP, which is 0.
uint64_t checked_call(uintptr_t f, uint64_t a, uint64_t b, uint64_t kept[11]);
__asm__(".text\n .p2align 2\n .globl _checked_call\n_checked_call:\n"
        "stp x29, x30, [sp, #-112]!\n mov x29, sp\n str x3, [sp, #96]\n"
        "stp x19, x20, [sp, #16]\n stp x21, x22, [sp, #32]\n stp x23, x24, [sp, #48]\n"
        "stp x25, x26, [sp, #64]\n stp x27, x28, [sp, #80]\n"
        "mov x19, #119\n mov x20, #120\n mov x21, #121\n mov x22, #122\n mov x23, #123\n"
        "mov x24, #124\n mov x25, #125\n mov x26, #126\n mov x27, #127\n mov x28, #128\n"
        "mov x9, x0\n mov x0, x1\n mov x1, x2\n blr x9\n ldr x9, [sp, #96]\n"
        "stp x19, x20, [x9]\n stp x21, x22, [x9, #16]\n stp x23, x24, [x9, #32]\n"
        "stp x25, x26, [x9, #48]\n stp x27, x28, [x9, #64]\n"
        "mov x10, sp\n sub x10, x10, x29\n str x10, [x9, #80]\n"
        "ldp x19, x20, [sp, #16]\n ldp x21, x22, [sp, #32]\n ldp x23, x24, [sp, #48]\n"
        "ldp x25, x26, [sp, #64]\n ldp x27, x28, [sp, #80]\n ldp x29, x30, [sp], #112\n ret\n");

// Call f and check that it keeps the registers that belong to the caller.
static uint64_t call(uintptr_t f, uint64_t a, uint64_t b) {
    uint64_t kept[11];
    uint64_t result = checked_call(f, a, b, kept);
    for (uint64_t i = 0; i < 10; i++)
        if (kept[i] != 119 + i) { printf("x%d is lost\n", (int)(19 + i)); exit(1); }
    if (kept[10]) { puts("x29 or sp is lost"); exit(1); }
    return result;
}

static uint64_t arguments[2];
static uintptr_t *functions;
static int count;

static void *cases(void *unused) {
    for (volatile int i = 0; i < count; i++) {
        if (!setjmp(back)) printf(" = %llu\n", (unsigned long long)call(functions[i], arguments[0], arguments[1]));
        fflush(stdout);
    }
    return unused;
}

// Some frames are larger than the stack of the main thread.
int main(int argc, char **argv) {
    unsigned long long entry, at;
    pthread_attr_t attributes;
    pthread_t thread;
    if (argc != 3 || scanf("%llx", &entry) != 1) return 2;
    for (int i = 0; i < 2; i++) arguments[i] = strtoull(argv[1 + i], NULL, 10);
    while (scanf("%llx", &at) == 1) {
        functions = realloc(functions, (size_t)(count + 1) * sizeof *functions);
        functions[count++] = (uintptr_t)mk_entry + (uintptr_t)(at - entry);
    }
    setvbuf(stderr, NULL, _IONBF, 0);
    if (pthread_attr_init(&attributes) || pthread_attr_setstacksize(&attributes, (size_t)1 << 30) ||
        pthread_create(&thread, &attributes, cases, NULL) || pthread_join(thread, NULL)) return 2;
    return 0;
}
