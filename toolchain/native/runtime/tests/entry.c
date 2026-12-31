// The program of entry.mkt in C. It takes the place of mk_entry, so that
// the runtime is tested without a native backend. The last two groups are
// only here, because the seed's C has other frames.
#include "../runtime.h"

// A named constant goes to __const, as in an object of the backend.
#define WRITE(print, s) do { static const uint8_t text[] = s; print(text, sizeof text - 1); } while (0)

static void line(int64_t n) { mk_print_int(n); mk_println(); }

static void numbers(void) {
    line(0); line(-1); line(INT64_MAX); line(INT64_MIN);
    mk_print_uint(0); mk_println();
    mk_print_uint(UINT64_MAX); mk_println();
    mk_print_bool(1); mk_print_bool(0); mk_println();
}

static void texts(void) {
    mk_print_bytes(0, 0);
    WRITE(mk_print_bytes, "a\0b %d %s \x80\xff\n");
    mk_eprint_bytes(0, 0);
    WRITE(mk_eprint_bytes, "error \0 stream\n");
    WRITE(mk_print_bytes, "no line end");
}

static void copy(void) {
    int64_t c;
    while ((c = mk_read_byte()) >= 0) {
        uint8_t one = (uint8_t)c;
        mk_print_bytes(&one, 1);
    }
    for (int i = 0; i < 3; i++) mk_print_int(mk_read_byte());
    mk_println();
}

static void sum(void) {
    uint64_t count = 0, total = 0;
    int64_t c;
    while ((c = mk_read_byte()) >= 0) count++, total += (uint64_t)c;
    mk_print_uint(count); WRITE(mk_print_bytes, " "); mk_print_uint(total); mk_println();
}

static void after_end(void) {
    while (mk_read_byte() >= 0) {}
    WRITE(mk_eprint_bytes, "more");
    line(mk_read_byte());
}

static void many(void) {
    for (uint64_t i = 0; i < 200000; i++) { mk_print_uint(i); mk_println(); }
}

static void fault(void) {
    WRITE(mk_print_bytes, "before");
    WRITE(mk_eprint_bytes, "warning\n");
    mk_fault(2, 1234567890123);
}

// Each call uses a little more than 1 KiB and touches it.
static uint64_t deep(uint64_t n) {
    volatile uint8_t frame[1024];
    frame[n % sizeof frame] = 1;
    return n ? deep(n - 1) + frame[n % sizeof frame] : 0;
}

uint32_t mk_entry(void) {
    switch (mk_read_byte()) {
    case 'n': numbers(); return 0;
    case 't': texts(); return 7;
    case 'c': copy(); return 0;
    case 's': sum(); return 0;
    case 'a': after_end(); return 0;
    case 'm': many(); return 1;
    case 'f': fault(); return 0;
    case 'x': return 255;
    case 'd': mk_print_uint(deep(200 * 1024)); return 0;
    case 'o': mk_print_uint(deep(UINT64_MAX)); return 0;
    case 'l': mk_fault(UINT32_MAX, UINT64_MAX);
    }
    WRITE(mk_print_bytes, "no such group");
    return 3;
}
