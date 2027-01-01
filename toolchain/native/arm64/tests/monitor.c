// Call every function of sweep.flow and its references with the same
// arguments, and compare the full result register or the fault. The seed's
// C is compiled with exit and fputs renamed, so that a fault returns here
// once it has written its message. A fault of the machine code comes here
// directly, with its class and position.
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef _Bool m_bool;
typedef uint8_t m_u8;
typedef uint16_t m_u16;
typedef uint32_t m_u32;
typedef uint64_t m_u64;
typedef int32_t m_i32;
typedef int64_t m_i64;
#include "prototypes.h"

typedef uint64_t function(uint64_t, uint64_t);
enum { NONE, BOOL = 1, U8 = 8, U16 = 16, U32 = 32, U64 = 64, I8 = 136, I16 = 144, I32 = 160, I64 = 192 };
enum side { NEITHER, FIRST, SECOND, BOTH };
struct row { const char *name, *variant; int first, second; enum side side; uint64_t constant; function *wide, *seed; };
#include "table.h"
enum { ROWS = sizeof rows / sizeof *rows };

uint32_t mk_entry(void);
static jmp_buf back;
static int messages;

int monitor_fputs(const char *text, FILE *file) {
    messages += file == stderr && !strcmp(text, "Makoto runtime check failed\n");
    return 0;
}

_Noreturn void monitor_exit(int status) { _longjmp(back, status ? status : -1); }

// The machine code passes the class and the position 7 of every function.
_Noreturn void mk_fault(uint32_t class, uint64_t position) {
    messages = 1;
    _longjmp(back, position == 7 ? (int)(1000 + class) : -4);
}

// Zero for a normal return, or the exit status of a proper fault.
static int run(function *f, uint64_t a, uint64_t b, uint64_t *value) {
    messages = 0;
    *value = 0;
    int status = _setjmp(back);
    if (!status) { *value = f(a, b); return messages ? -2 : 0; }
    return messages == 1 ? status : -3;
}

static uint64_t extend(uint64_t x, int type) {
    int bits = type % 128;
    if (bits == 64) return x;
    x &= (1ull << bits) - 1;
    return type > 128 && x >> (bits - 1) ? x | ~0ull << bits : x;
}

// Every value of a type of up to 8 bits, or up to 16 bits for a function
// of one argument. Otherwise all shift amounts near a width and all
// numbers near a power of two, with both signs.
static size_t values(int type, int alone, uint64_t *out) {
    int bits = type % 128;
    size_t n = 0;
    if (type == NONE) { out[0] = 0; return 1; }
    if (bits <= (alone ? 16 : 8)) {
        for (uint64_t x = 0; x < 1ull << bits; x++) out[n++] = extend(x, type);
        return n;
    }
    for (uint64_t x = 0; x < 130; x++) out[n++] = extend(x, type);
    for (int e = 0; e < bits; e++)
        for (int d = -2; d <= 2; d++) {
            out[n++] = extend((1ull << e) + (uint64_t)d, type);
            out[n++] = extend(0 - (1ull << e) + (uint64_t)d, type);
        }
    return n;
}

static uint64_t state = 0x9e3779b97f4a7c15;

// Uniform in the number of significant bits, with either sign.
static uint64_t next(int type) {
    state ^= state << 13; state ^= state >> 7; state ^= state << 17;
    uint64_t x = state * 0x2545f4914f6cdd1d;
    uint64_t y = x >> (x & 63);
    return extend(x & 64 ? 0 - y : y, type);
}

static long cases, faults, failures;

// The class that a fault of the function must have.
static int class(const struct row *r, uint64_t b) {
    if (!strncmp(r->name, "div_", 4) || !strncmp(r->name, "rem_", 4)) return b ? 2 : 3;
    return !strncmp(r->name, "sh", 2) && b >= (uint64_t)(r->first % 128) ? 4 : 2;
}

static void compare(const struct row *r, function *subject, uint64_t a, uint64_t b) {
    uint64_t got, wide, seed;
    // With a constant the other operand is the only argument.
    int s = r->side == FIRST ? run(subject, b, 0, &got) : r->side == SECOND ? run(subject, a, 0, &got) : run(subject, a, b, &got);
    int w = run(r->wide, a, b, &wide);
    int d = r->seed ? run(r->seed, a, b, &seed) : w;
    if (!r->seed) seed = wide;
    cases++;
    faults += w != 0;
    if (s == (w ? 1000 + class(r, b) : 0) && got == wide && d == w && seed == wide && (w == 0 || w == 101)) return;
    printf("%s%s(%#llx, %#llx): got %d %#llx, chapter 01 %d %#llx, seed %d %#llx\n", r->name, r->variant,
           (unsigned long long)a, (unsigned long long)b, s, (unsigned long long)got,
           w, (unsigned long long)wide, d, (unsigned long long)seed);
    if (++failures == 20) exit(1);
}

// With an argument, run only the functions whose names start with it.
int main(int argc, char **argv) {
    static uint64_t first[1 << 16], second[1 << 16];
    // The symbol table of this executable: _mk_entry, then every _mk_f<id>.
    unsigned long long entry, at;
    if (scanf("%llx", &entry) != 1) return 2;
    int direct = 0;
    for (int i = 0; i < ROWS; i++) {
        const struct row *r = &rows[i];
        if (scanf("%llx", &at) != 1) return 2;
        if (argc > 1 && strncmp(r->name, argv[1], strlen(argv[1]))) continue;
        function *subject = (function *)((uintptr_t)mk_entry + (uintptr_t)(at - entry));
        // Both have to take the same values if they are one register.
        int one = r->second == NONE || r->side != NEITHER;
        size_t n = 1, m = 1;
        first[0] = second[0] = r->constant;
        if (r->side != FIRST) n = values(r->first, one, first);
        if (r->side == NEITHER || r->side == FIRST) m = values(r->second, one, second);
        for (size_t j = 0; j < n; j++)
            for (size_t k = 0; k < m; k++) compare(r, subject, first[j], r->side == BOTH ? first[j] : second[k]);
        for (int j = 0; j < (r->side == NEITHER ? 20000 : 2000); j++) {
            uint64_t a = r->side == FIRST ? r->constant : next(r->first);
            compare(r, subject, a, r->side == BOTH ? a : r->side == SECOND ? r->constant : r->second == NONE ? 0 : next(r->second));
        }
        direct += r->seed != NULL;
    }
    printf("%d functions, %d also against the seed's own operator, %ld cases, %ld faults, %ld failures\n",
           ROWS, direct, cases, faults, failures);
    return failures != 0;
}
