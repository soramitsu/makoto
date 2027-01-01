// The C that native programs still need: the process entry, input and
// output, and the fault exit. Each function has the text and the order of
// effects of the seed compiler's C runtime. imports.txt lists the symbols
// that this file may use.
#include "runtime.h"
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>

// The seed prints one message for every fault, so the class and position
// stay unused here. tests/faults.c replaces this function and prints them.
// exit writes the output that is still buffered.
#ifndef MK_OTHER_FAULT
_Noreturn void mk_fault(uint32_t class, uint64_t position) {
    (void)class;
    (void)position;
    fputs("Makoto runtime check failed\n", stderr);
    exit(101);
}
#endif

// Input, output and the entry have no position in the program.
static void check(_Bool good) {
    if (!good) mk_fault(0, 0);
}

void mk_print_int(int64_t n) { check(printf("%lld", (long long)n) >= 0); }

void mk_print_uint(uint64_t n) { check(printf("%llu", (unsigned long long)n) >= 0); }

void mk_print_bool(uint64_t b) { check(fputs(b ? "true" : "false", stdout) >= 0); }

void mk_println(void) { check(putchar(10) != EOF); }

void mk_print_bytes(const uint8_t *data, uint64_t len) { check(fwrite(data, 1, len, stdout) == len); }

void mk_eprint_bytes(const uint8_t *data, uint64_t len) { check(fwrite(data, 1, len, stderr) == len); }

// Only the program's thread reads, so the lock that getchar takes for every
// byte is left out. Both take bytes from the same buffer and fill it with
// the same function, so errors and the end of the input are the same.
int64_t mk_read_byte(void) {
    int c = getchar_unlocked();
    check(c != EOF || !ferror(stdin));
    return c == EOF ? -1 : c;
}

// The signals that the process blocked when it started.
static sigset_t blocked;

static void *root(void *status) {
    check(pthread_sigmask(SIG_SETMASK, &blocked, NULL) == 0);
    *(int *)status = (int)mk_entry();
    check(fflush(stdout) == 0);
    return NULL;
}

// Native frames are larger than those of optimized C, so the entry runs on
// the stack that the seed gives programs with wide arrays. The thread
// library puts a guard page below it.
//
// This thread only waits, and it blocks every signal. So a write to a
// closed pipe stops the program inside the write, as it does with one
// thread. Otherwise this thread would receive the signal, and the program
// could go on and report a fault first.
int main(void) {
    pthread_attr_t attributes;
    pthread_t thread;
    sigset_t all;
    int status = 101;
    sigfillset(&all);
    check(pthread_sigmask(SIG_SETMASK, &all, &blocked) == 0);
    check(pthread_attr_init(&attributes) == 0);
    check(pthread_attr_setstacksize(&attributes, 256u * 1024u * 1024u) == 0);
#ifdef __linux__
    // The functions of a static musl do not touch every page of their
    // frames. This is more than any of those that the runtime calls has.
    check(pthread_attr_setguardsize(&attributes, 65536) == 0);
#endif
    check(pthread_create(&thread, &attributes, root, &status) == 0);
    check(pthread_attr_destroy(&attributes) == 0);
    check(pthread_join(thread, NULL) == 0);
    return status;
}
