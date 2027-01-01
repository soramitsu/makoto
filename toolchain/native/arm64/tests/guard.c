// Run a program on a stack whose guard page has writable memory below it.
// The program recurses without end. It has to stop in the guard page, and
// must not have written below it.
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

uint32_t mk_entry(void);
// A page of macOS on arm64, or of a Linux with the smallest ones.
#ifdef __APPLE__
enum { PAGE = 16384 };
#else
enum { PAGE = 4096 };
#endif
enum { BELOW = 1024 * PAGE, STACK = 512 * PAGE };
static uint8_t *memory;

_Noreturn void mk_fault(uint32_t class, uint64_t position) {
    printf("fault %u %llu\n", class, (unsigned long long)position);
    exit(1);
}

void mk_println(void) {}

static void stop(int number, siginfo_t *info, void *context) {
    uint8_t *at = info->si_addr;
    (void)context;
    for (long i = BELOW - 1; i >= 0; i--)
        if (memory[i] != 0x5a) { printf("signal %d, but written %ld bytes below the guard page\n", number, BELOW - i); fflush(stdout); _exit(1); }
    if (at < memory + BELOW || at >= memory + BELOW + PAGE) {
        printf("signal %d at %td from the guard page\n", number, at - (memory + BELOW));
        fflush(stdout);
        _exit(1);
    }
    _exit(0);
}

static void *run(void *unused) {
    static uint8_t other[65536];
    stack_t stack = {.ss_sp = other, .ss_size = sizeof other};
    struct sigaction action = {.sa_sigaction = stop, .sa_flags = SA_SIGINFO | SA_ONSTACK};
    if (sigaltstack(&stack, NULL) || sigaction(SIGSEGV, &action, NULL) || sigaction(SIGBUS, &action, NULL)) return unused;
    mk_entry();
    puts("the recursion ended");
    return unused;
}

int main(void) {
    pthread_attr_t attributes;
    pthread_t thread;
    memory = mmap(NULL, BELOW + PAGE + STACK, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE, -1, 0);
    if (memory == MAP_FAILED) return 2;
    memset(memory, 0x5a, BELOW);
    if (mprotect(memory + BELOW, PAGE, PROT_NONE) || pthread_attr_init(&attributes) ||
        pthread_attr_setstack(&attributes, memory + BELOW + PAGE, STACK) ||
        pthread_create(&thread, &attributes, run, NULL) || pthread_join(thread, NULL)) return 2;
    return 1;
}
