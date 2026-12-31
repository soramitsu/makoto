// A reference for the arm64 backend: an interpreter of Flow 2 that shares
// nothing with it. Integers are computed exactly in 128 bits and compared
// with the range of their type, as in chapter 01, section 6.1.
//   interpret FILE           run the entry function like the runtime does
//   interpret FILE A B       call every function whose name starts with
//                            case_ with the arguments A and B, and print
//                            what driver.c prints for the machine code
// Faults print their class and position, as runtime/tests/faults.c does.
// Status 3 means that the program ran for too long.
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 wide;
enum { VOID, BOOL, U8, U16, U32, U64, I8, I16, I32, I64, PTR, TYPES };
static const char *type_names[TYPES] = {"void", "bool", "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "ptr"};
static const int bits[TYPES] = {0, 1, 8, 16, 32, 64, 8, 16, 32, 64, 64};
static const char *class_names[] = {"none", "bounds", "overflow", "div_zero", "shift", "unreachable", "variant",
                                    "precondition", "postcondition", "invariant", "termination", "assertion"};

struct line { char *word[70]; int words; };
struct block { struct line *lines; int count; };
struct function { char *name; int parameters, result, registers, slots, blocks; int *types; uint64_t *sizes; struct block *block; };

static struct function *functions;
static int function_count, entry;
static uint8_t **data, **globals;
static uint64_t *data_sizes;
static char *text;
static jmp_buf back;
static long steps;

static void bad(const char *why) { fprintf(stderr, "interpret: %s\n", why); exit(2); }

static struct line next_line(void) {
    struct line l = {0};
    char *end = strchr(text, '\n');
    if (!end) bad("no line end");
    *end = 0;
    for (char *w = strtok(text, " "); w; w = strtok(NULL, " ")) {
        if (l.words == 70) bad("line too long");
        l.word[l.words++] = w;
    }
    text = end + 1;
    return l;
}

static int type(const char *name) {
    for (int t = 0; t < TYPES; t++) if (!strcmp(name, type_names[t])) return t;
    bad("type");
    return 0;
}

// The lists of registers and slots can be longer than a line structure.
static int list(const char *head, char ***out) {
    char *end = strchr(text, '\n');
    size_t n = strlen(head);
    if (!end || strncmp(text, head, n)) bad(head);
    *end = 0;
    char **words = malloc(((size_t)(end - text) / 2 + 1) * sizeof *words);
    int count = 0;
    for (char *w = strtok(text + n, " "); w; w = strtok(NULL, " ")) words[count++] = w;
    if (count == 1 && !strcmp(words[0], "-")) count = 0;
    text = end + 1;
    *out = words;
    return count;
}

static int terminates(const char *w) { return !strcmp(w, "jump") || !strcmp(w, "branch") || !strcmp(w, "ret") || !strcmp(w, "trap"); }

static void read_function(struct line head) {
    functions = realloc(functions, (size_t)(function_count + 1) * sizeof *functions);
    struct function *f = &functions[function_count++];
    memset(f, 0, sizeof *f);
    f->name = head.word[2];
    f->parameters = atoi(head.word[3]);
    f->result = type(head.word[4]);
    char **words;
    f->registers = list("regs", &words);
    f->types = calloc((size_t)f->registers + 1, sizeof *f->types);
    for (int i = 0; i < f->registers; i++) f->types[i] = type(words[i]);
    f->slots = list("slots", &words);
    f->sizes = calloc((size_t)f->slots + 1, sizeof *f->sizes);
    for (int i = 0; i < f->slots; i++) f->sizes[i] = strtoull(words[i], NULL, 10);
    struct line l = next_line();
    int room = 0;
    while (!strcmp(l.word[0], "block")) {
        if (f->blocks == room) f->block = realloc(f->block, (size_t)(room = room * 2 + 8) * sizeof *f->block);
        struct block *b = &f->block[f->blocks++];
        int have = 0;
        memset(b, 0, sizeof *b);
        do {
            l = next_line();
            if (b->count == have) b->lines = realloc(b->lines, (size_t)(have = have * 2 + 8) * sizeof *b->lines);
            b->lines[b->count++] = l;
        } while (!terminates(l.word[0]));
        l = next_line();
    }
    if (strcmp(l.word[0], "endfunc")) bad("endfunc");
}

static void read_program(const char *path) {
    FILE *file = fopen(path, "rb");
    if (!file) bad("cannot open the program");
    fseek(file, 0, SEEK_END);
    size_t size = (size_t)ftell(file);
    rewind(file);
    text = malloc(size + 1);
    if (fread(text, 1, size, file) != size) bad("cannot read the program");
    text[size] = 0;
    fclose(file);
    int items = 0, places = 0;
    struct line l = next_line();
    if (strcmp(l.word[0], "flow") || strcmp(l.word[1], "2")) bad("not Flow 2");
    for (l = next_line(); strcmp(l.word[0], "end"); l = next_line()) {
        if (!strcmp(l.word[0], "data")) {
            data = realloc(data, (size_t)(items + 1) * sizeof *data);
            data_sizes = realloc(data_sizes, (size_t)(items + 1) * sizeof *data_sizes);
            size_t n = strcmp(l.word[2], "-") ? strlen(l.word[2]) / 2 : 0;
            data[items] = malloc(n + 1);
            data_sizes[items] = n;
            for (size_t i = 0; i < n; i++) {
                char pair[3] = {l.word[2][2 * i], l.word[2][2 * i + 1], 0};
                data[items][i] = (uint8_t)strtoul(pair, NULL, 16);
            }
            items++;
        } else if (!strcmp(l.word[0], "global")) {
            globals = realloc(globals, (size_t)(places + 1) * sizeof *globals);
            globals[places++] = calloc(strtoull(l.word[2], NULL, 10), 1);
        } else if (!strcmp(l.word[0], "func")) read_function(l);
        else if (!strcmp(l.word[0], "entry")) entry = atoi(l.word[1]);
        else bad("unknown item");
    }
}

static int is_signed(int t) { return t >= I8 && t <= I64; }

// The exact value of a register, which holds it modulo 2^64.
static wide exact(int t, uint64_t x) { return is_signed(t) ? (wide)(int64_t)x : (wide)x; }

static int fits(int t, wide x) {
    wide one = 1;
    if (is_signed(t)) return x >= -(one << (bits[t] - 1)) && x < one << (bits[t] - 1);
    return x >= 0 && x < one << bits[t];
}

// The value modulo 2^M, read in the type.
static uint64_t reduce(int t, wide x) {
    unsigned __int128 low = (unsigned __int128)x & (((unsigned __int128)1 << bits[t]) - 1);
    if (is_signed(t) && low >> (bits[t] - 1)) return (uint64_t)(low - ((unsigned __int128)1 << bits[t]));
    return (uint64_t)low;
}

static _Noreturn void fault(int class, uint64_t position) {
    fflush(stdout);
    fprintf(stderr, "fault %d %llu\n", class, (unsigned long long)position);
    longjmp(back, 1);
}

static int class_number(const char *name) {
    for (int i = 1; i < 12; i++) if (!strcmp(name, class_names[i])) return i;
    bad("class");
    return 0;
}

static wide floor_shift(wide x, int count) {
    wide p = (wide)1 << count;
    return x >= 0 ? x / p : -((p - 1 - x) / p);
}

static uint64_t arithmetic(const char *op, int t, int other, uint64_t x, uint64_t y, uint64_t at) {
    wide a = exact(t, x), b = exact(other, y), r;
    int wraps = op[strlen(op) - 1] == 'w';
    if (!strncmp(op, "add", 3)) r = a + b;
    else if (!strncmp(op, "sub", 3)) r = a - b;
    else if (!strncmp(op, "mul", 3)) r = (wide)((unsigned __int128)a * (unsigned __int128)b);
    else if (!strcmp(op, "div") || !strcmp(op, "rem")) {
        if (b == 0) fault(3, at);
        r = a / b;
        if (!fits(t, r)) fault(2, at);
        if (op[0] == 'r') r = a - r * b;
        return reduce(t, r);
    } else if (!strncmp(op, "sh", 2)) {
        if (b >= bits[t]) fault(4, at);
        if (op[2] == 'r') return reduce(t, floor_shift(a, (int)b));
        // The largest product is 2^64 times 2^63.
        r = a * ((wide)1 << (int)b);
    } else if (!strcmp(op, "neg")) r = -a;
    else bad(op);
    // Only the product of two u64 can exceed 127 bits.
    if (!wraps && (!fits(t, r) || (op[0] == 'm' && a > 0 && b > 0 && (unsigned __int128)r >> 127))) fault(2, at);
    return reduce(t, r);
}

static uint64_t load(int t, const uint8_t *p) {
    uint64_t x = 0;
    int n = t == BOOL ? 1 : bits[t] / 8;
    for (int i = 0; i < n; i++) x |= (uint64_t)p[i] << (8 * i);
    return reduce(t == BOOL ? U8 : t, (wide)x);
}

static void store(int t, uint8_t *p, uint64_t x) {
    int n = t == BOOL ? 1 : bits[t] / 8;
    for (int i = 0; i < n; i++) p[i] = (uint8_t)(x >> (8 * i));
}

static uint64_t runtime(const char *name, const uint64_t *a) {
    if (!strcmp(name, "print_int")) printf("%lld", (long long)a[0]);
    else if (!strcmp(name, "print_uint")) printf("%llu", (unsigned long long)a[0]);
    else if (!strcmp(name, "print_bool")) printf("%s", a[0] ? "true" : "false");
    else if (!strcmp(name, "println")) putchar('\n');
    else if (!strcmp(name, "print_bytes")) fwrite((void *)a[0], 1, a[1], stdout);
    else if (!strcmp(name, "eprint_bytes")) { fflush(stdout); fwrite((void *)a[0], 1, a[1], stderr); }
    else if (!strcmp(name, "read_byte")) return (uint64_t)(int64_t)getchar();
    else if (!strcmp(name, "realloc")) return (uint64_t)realloc((void *)a[0], a[1]);
    else if (!strcmp(name, "free")) free((void *)a[0]);
    else if (!strcmp(name, "memcpy")) memcpy((void *)a[0], (void *)a[1], a[2]);
    else if (!strcmp(name, "memmove")) memmove((void *)a[0], (void *)a[1], a[2]);
    else bad(name);
    return 0;
}

static uint64_t run(int id, const uint64_t *arguments) {
    struct function *f = &functions[id];
    uint64_t *r = calloc((size_t)f->registers + 1, sizeof *r);
    uint8_t **slots = calloc((size_t)f->slots + 1, sizeof *slots);
    for (int i = 0; i < f->slots; i++) {
        slots[i] = malloc(f->sizes[i]);
        memset(slots[i], 0xa5, f->sizes[i]);
    }
    memcpy(r, arguments, (size_t)f->parameters * sizeof *r);
    uint64_t at = 0, result = 0;
    int n = 0;
    for (struct line *l = f->block[0].lines;; l++) {
        if (++steps > 40000000) { fputs("interpret: too many steps\n", stderr); exit(3); }
        char **w = l->word;
        const char *op = w[0];
#define R(i) r[atoi(w[i])]
#define T(i) f->types[atoi(w[i])]
#define N(i) strtoull(w[i], NULL, 10)
        if (!strcmp(op, "at")) at = N(1);
        else if (!strcmp(op, "const")) R(1) = w[2][0] == '-' ? 0 - strtoull(w[2] + 1, NULL, 10) : N(2);
        else if (!strcmp(op, "move")) R(1) = R(2);
        else if (!strcmp(op, "and")) R(1) = R(2) & R(3);
        else if (!strcmp(op, "or")) R(1) = R(2) | R(3);
        else if (!strcmp(op, "xor")) R(1) = R(2) ^ R(3);
        else if (!strcmp(op, "not")) R(1) = reduce(T(1), -1 - exact(T(2), R(2)));
        else if (!strcmp(op, "neg")) R(1) = arithmetic(op, T(1), T(1), R(2), 0, at);
        else if (l->words == 4 && (!strncmp(op, "add", 3) || !strncmp(op, "sub", 3) || !strncmp(op, "mul", 3) ||
                 !strcmp(op, "div") || !strcmp(op, "rem") || !strncmp(op, "sh", 2)) && strcmp(op, "addr"))
            R(1) = arithmetic(op, T(1), T(3), R(2), R(3), at);
        else if (!strcmp(op, "eq")) R(1) = R(2) == R(3);
        else if (!strcmp(op, "ne")) R(1) = R(2) != R(3);
        else if (!strcmp(op, "lt")) R(1) = exact(T(2), R(2)) < exact(T(2), R(3));
        else if (!strcmp(op, "le")) R(1) = exact(T(2), R(2)) <= exact(T(2), R(3));
        else if (!strcmp(op, "gt")) R(1) = exact(T(2), R(2)) > exact(T(2), R(3));
        else if (!strcmp(op, "ge")) R(1) = exact(T(2), R(2)) >= exact(T(2), R(3));
        else if (!strcmp(op, "cast")) {
            if (!fits(T(1), exact(T(2), R(2)))) fault(2, at);
            R(1) = R(2);
        } else if (!strcmp(op, "castw")) R(1) = reduce(T(1), exact(T(2), R(2)));
        else if (!strcmp(op, "addr")) {
            uint8_t *base = w[2][0] == 's' ? slots[N(3)] : w[2][0] == 'g' ? globals[N(3)] : data[N(3)];
            R(1) = (uint64_t)(base + N(4));
        } else if (!strcmp(op, "offset")) R(1) = R(2) + N(3);
        else if (!strcmp(op, "index")) R(1) = R(2) + R(3) * N(4);
        else if (!strcmp(op, "load")) R(1) = load(T(1), (uint8_t *)(R(2) + N(3)));
        else if (!strcmp(op, "store")) store(T(3), (uint8_t *)(R(1) + N(2)), R(3));
        else if (!strcmp(op, "zero")) memset((void *)R(1), 0, N(2));
        else if (!strcmp(op, "copy")) memmove((void *)R(1), (void *)R(2), N(3));
        else if (!strcmp(op, "bounds")) { if (R(1) >= R(2)) fault(1, at); }
        else if (!strcmp(op, "check")) { if (!R(1)) fault(class_number(w[2]), at); }
        else if (!strcmp(op, "call") || !strcmp(op, "rt")) {
            uint64_t a[70] = {0};
            for (int i = 3; i < l->words; i++) a[i - 3] = R(i);
            uint64_t x = op[0] == 'c' ? run(atoi(w[2]), a) : runtime(w[2], a);
            if (w[1][0] != '-') R(1) = x;
        } else if (!strcmp(op, "str")) fwrite(data[N(1)], 1, data_sizes[N(1)], stdout);
        else if (!strcmp(op, "trap")) fault(class_number(w[1]), at);
        else if (!strcmp(op, "ret")) { if (w[1][0] != '-') result = R(1); break; }
        else {
            if (!strcmp(op, "jump")) n = atoi(w[1]);
            else if (!strcmp(op, "branch")) n = R(1) ? atoi(w[2]) : atoi(w[3]);
            else bad(op);
            l = f->block[n].lines - 1;
        }
    }
    for (int i = 0; i < f->slots; i++) free(slots[i]);
    free(slots);
    free(r);
    return result;
}

int main(int argc, char **argv) {
    if (argc != 2 && argc != 4) return 2;
    read_program(argv[1]);
    if (argc == 2) {
        if (setjmp(back)) { fflush(stdout); return 101; }
        uint64_t status = run(entry, NULL);
        fflush(stdout);
        return functions[entry].result == VOID ? 0 : (int)status;
    }
    uint64_t arguments[2] = {strtoull(argv[2], NULL, 10), strtoull(argv[3], NULL, 10)};
    setvbuf(stderr, NULL, _IONBF, 0);
    for (int i = 0; i < function_count; i++) {
        if (strncmp(functions[i].name, "case_", 5)) continue;
        steps = 0;
        if (!setjmp(back)) printf(" = %llu\n", (unsigned long long)run(i, arguments));
        fflush(stdout);
    }
    return 0;
}
