// The runtime for tests of fault classes and positions. A fault prints
//   fault <class> <position>
// on standard error, both as numbers, and exits with status 101. Everything
// else is runtime.c. A failed write or read has class 0 and position 0.
#define MK_OTHER_FAULT
#include "../runtime.c"

// Decimal digits without printf, so that this object needs no import that
// runtime.o does not have.
static void digits(uint64_t n) {
    char text[21];
    char *at = text + sizeof text - 1;
    *at = 0;
    do {
        *--at = (char)('0' + n % 10);
        n /= 10;
    } while (n);
    fputs(at, stderr);
}

_Noreturn void mk_fault(uint32_t class, uint64_t position) {
    fputs("fault ", stderr);
    digits(class);
    fputs(" ", stderr);
    digits(position);
    fputs("\n", stderr);
    exit(101);
}
