// Call every function of measures.mkt, compiled natively and through the
// seed's C, with the same arguments. Compare the result, or the fault if
// the measure does not descend. Both are compiled so that a fault returns
// here once it has written its message, as in arm64/tests/monitor.c.
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint8_t m_u8;
typedef uint16_t m_u16;
typedef uint32_t m_u32;
typedef uint64_t m_u64;
typedef size_t m_usize;
typedef int8_t m_i8;
typedef int16_t m_i16;
typedef int32_t m_i32;
typedef int64_t m_i64;
#include "prototypes.h"

typedef uint64_t function(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
enum { NONE, U8 = 8, U16 = 16, U32 = 32, U64 = 64, USIZE = 64, I8 = 136, I16 = 144, I32 = 160, I64 = 192 };
struct row { const char *form; int types[3], count; function *seed; };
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

// The result, or 1000 and the exit status of a proper fault.
static uint64_t run(function *f, const uint64_t *x) {
    messages = 0;
    int status = _setjmp(back);
    if (!status) return f(x[0], x[1], x[2], x[3], x[4], x[5]);
    return messages == 1 ? 1000 + (uint64_t)status : 9999;
}

static uint64_t extend(uint64_t x, int type) {
    int bits = type % 128;
    if (bits == 64) return x;
    x &= (1ull << bits) - 1;
    return type > 128 && x >> (bits - 1) ? x | ~0ull << bits : x;
}

static uint64_t state;

static uint64_t roll(void) {
    state ^= state << 13; state ^= state >> 7; state ^= state << 17;
    return state * 0x2545f4914f6cdd1d >> 8;
}

// Uniform in the number of significant bits, near a power of two, or small,
// with either sign.
static uint64_t next(int type) {
    uint64_t x = roll() % 200, how = roll() % 5;
    if (how < 2) x = (roll() << 32 ^ roll()) >> roll() % 64;
    else if (how < 4) x = (1ull << roll() % 64) + roll() % 5 - 2;
    return extend(roll() % 2 ? 0 - x : x, type);
}

// The next set of arguments: unrelated, the same, or close to the last.
static void follow(const struct row *r, const uint64_t *last, uint64_t *x) {
    int how = (int)(roll() % 8), one = (int)(roll() % (uint64_t)r->count);
    for (int i = 0; i < r->count; i++) {
        x[i] = last[i];
        if (how < 2 || (how == 2 && i == one)) x[i] = next(r->types[i]);
        else if (how == 3 || (how < 7 && i == one)) x[i] = extend(x[i] + roll() % 5 - 2, r->types[i]);
    }
}

int main(int argc, char **argv) {
    long cases = 0, faults = 0, failures = 0, tuples = argc > 1 ? atol(argv[1]) : 1;
    unsigned long long entry, at;
    state = 0x9e3779b97f4a7c15;
    if (scanf("%llx", &entry) != 1) return 2;
    for (int i = 0; i < ROWS; i++) {
        const struct row *r = &rows[i];
        if (scanf("%llx", &at) != 1) return 2;
        function *native = (function *)((uintptr_t)mk_entry + (uintptr_t)(at - entry));
        long stopped = 0, passed = 0;
        for (long n = 0; n < tuples; n++) {
            uint64_t x[6], y[6];
            for (int j = 0; j < r->count; j++) x[j] = next(r->types[j]);
            for (int j = r->count; j < 6; j += r->count) follow(r, x + j - r->count, x + j);
            // Most sets do not descend one way. Then they often do the other.
            for (int j = 0; j < 6; j++) y[j] = x[6 - r->count - j / r->count * r->count + j % r->count];
            for (int way = 0; way < 2; way++) {
                const uint64_t *z = way ? y : x;
                uint64_t want = run(r->seed, z), got = run(native, z);
                stopped += want == 1101;
                passed += want == (uint64_t)(6 / r->count - 1);
                if (want == got) continue;
                printf("%s, types %d %d %d: got %llu, seed %llu for", r->form, r->types[0], r->types[1], r->types[2],
                       (unsigned long long)got, (unsigned long long)want);
                for (int j = 0; j < 6; j++) printf(" %#llx", (unsigned long long)z[j]);
                puts("");
                if (++failures == 20) return 1;
            }
        }
        // A loop that always or never faults would test nothing.
        if (stopped + passed != 2 * tuples || stopped < 10 || passed < 10) {
            printf("%s, types %d %d %d: %ld faults and %ld results\n", r->form, r->types[0], r->types[1], r->types[2], stopped, passed);
            failures++;
        }
        cases += 2 * tuples;
        faults += stopped;
    }
    printf("%d %ld %ld %ld\n", ROWS, cases, faults, failures);
    return failures != 0;
}
