// Write a random Flow 2 program without undefined behavior, for the
// comparison of the backend with interpret.c.
//   generate SEED CASES > PROGRAM.flow
// Every case is a function case_<n> of two u64 with a u64 result. It calls
// helpers with up to 64 parameters. Blocks jump forwards, and backwards a
// few times, and are then written in another order. A register is read where its own block or a dominating one
// has written it. Every pointer register belongs to one item, and points
// at most REACH bytes into it, so that all accesses are inside. Slots are
// cleared first. Most operations wrap. One case in three also has those
// that can fault.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { VOID, BOOL, U8, U16, U32, U64, I8, I16, I32, I64, PTR };
static const char *names[] = {"void", "bool", "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "ptr"};
static const int bits[] = {0, 1, 8, 16, 32, 64, 8, 16, 32, 64, 64};
enum { REACH = 64, MOST = 1200, BLOCKS = 40 };

// Blocks are collected before they are written in their final order.
static FILE *out;
#define printf(...) fprintf(out, __VA_ARGS__)
#define puts(line) fprintf(out, "%s\n", line)

static uint64_t state;
static uint64_t next(void) {
    state ^= state << 13; state ^= state >> 7; state ^= state << 17;
    return state * 0x2545f4914f6cdd1d;
}
static int upto(int n) { return (int)((next() >> 20) % (uint64_t)n); }
static int chance(int percent) { return upto(100) < percent; }

struct signature { int parameters, result, types[64]; } made[4000];
static int functions, globals, items, risky, helpers_from;
static int global_sizes[8];
static uint64_t item_sizes[8];

static int types[MOST], registers, parameters;
// The item of a pointer: 0 slot, 1 global, 2 data, 3 a parameter.
static int item_kind[MOST], item_number[MOST];
static uint64_t slot_sizes[12];
static int slots;
static unsigned char written[BLOCKS][MOST];
static int now, blocks, dominated[BLOCKS][BLOCKS];
static int recent[8], recents;
// Registers written once, by const or addr.
static unsigned char fixed[MOST];
static int fuel;

static int integer(void) { return U8 + upto(8); }
static int signed_type(int t) { return t >= I8 && t <= I64; }

static int readable(int r) {
    for (int b = 0; b < now; b++) if (dominated[now][b] && written[b][r]) return 1;
    return written[now][r];
}

static void wrote(int r) { written[now][r] = 1; recent[recents++ % 8] = r; }

static void constant(int r) {
    int t = types[r];
    if (t == BOOL) { printf("const %d %d\n", r, upto(2)); wrote(r); return; }
    uint64_t x = next() >> upto(64);
    if (chance(50)) x = (uint64_t)upto(70);
    if (chance(10)) x = ((uint64_t)1 << upto(64)) - (uint64_t)upto(2);
    if (chance(5)) x = 4090 + (uint64_t)upto(12);
    if (chance(5)) x = 0;
    if (chance(8)) x = ~x;
    if (signed_type(t)) {
        int64_t v = bits[t] == 64 ? (int64_t)x : (int64_t)(x << (64 - bits[t])) >> (64 - bits[t]);
        printf("const %d %lld\n", r, (long long)v);
    } else printf("const %d %llu\n", r, (unsigned long long)(bits[t] == 64 ? x : x & (((uint64_t)1 << bits[t]) - 1)));
    wrote(r);
}

static uint64_t item_size(int r) {
    int k = item_number[r];
    return item_kind[r] == 0 ? slot_sizes[k] : item_kind[r] == 1 ? (uint64_t)global_sizes[k] : item_kind[r] == 2 ? item_sizes[k] : 4 * REACH;
}

static void address(int r) {
    static const char *kinds[] = {"slot", "global", "data"};
    printf("addr %d %s %d %d\n", r, kinds[item_kind[r]], item_number[r], upto(REACH + 1));
    wrote(r);
}

// Every type has registers to write to, since the first ones after the
// parameters have all the types.
static int target(int t) {
    for (int tries = 0; tries < 200; tries++) {
        int r = parameters + upto(registers - parameters);
        if (types[r] == t && !fixed[r] && r != fuel) return r;
    }
    for (int r = parameters; r < registers; r++) if (types[r] == t && !fixed[r] && r != fuel) return r;
    abort();
}

static int source(int t) {
    if (chance(50))
        for (int i = 0; i < 8; i++) {
            int r = recent[(recents + i) % 8];
            if (r < registers && types[r] == t && readable(r)) return r;
        }
    for (int tries = 0; tries < 40; tries++) {
        int r = upto(registers);
        if (types[r] == t && readable(r) && r != fuel) return r;
        // The one write of a fixed register.
        if (types[r] == t && fixed[r] == 1 && t != PTR && chance(20)) { fixed[r] = 2; constant(r); return r; }
    }
    int r = target(t);
    constant(r);
    return r;
}

// A readable pointer with room for writes if so asked, or -1.
static int pointer(int writes) {
    for (int tries = 0; tries < 60; tries++) {
        int r = upto(registers);
        if (types[r] != PTR || (writes && item_kind[r] == 2)) continue;
        if (readable(r)) return r;
        if (item_kind[r] < 3 && fixed[r] < 2 && chance(30)) {
            if (fixed[r]) fixed[r] = 2;
            address(r);
            return r;
        }
    }
    return -1;
}

static void position(void) { if (chance(50)) printf("at %d\n", upto(3) ? upto(1000) : (int)(next() >> 34)); }

static uint64_t bytes(int t) { return t == BOOL ? 1 : (uint64_t)bits[t] / 8; }

static void print(void) {
    int t = chance(15) ? BOOL : integer(), a = source(t);
    if (t == BOOL) { printf("rt - print_bool %d\n", a); return; }
    int d = target(signed_type(t) ? I64 : U64);
    if (t != U64 && t != I64) { printf("castw %d %d\n", d, a); wrote(d); a = d; }
    printf("rt - print_%s %d\n", signed_type(t) ? "int" : "uint", a);
    if (chance(60)) puts("rt - println");
}

static void call(void) {
    if (functions == helpers_from) return;
    int id = helpers_from + upto(functions - helpers_from), a[64];
    struct signature *s = &made[id];
    for (int i = 0; i < s->parameters; i++) {
        a[i] = s->types[i] == PTR ? pointer(1) : source(s->types[i]);
        // A callee gets 4 * REACH bytes.
        if (a[i] < 0 || (s->types[i] == PTR && (item_kind[a[i]] == 3 || item_size(a[i]) < 5 * REACH))) return;
        // Constants for later arguments can have replaced this one, but it
        // is still readable.
    }
    int d = s->result == VOID || s->result == PTR ? -1 : target(s->result);
    if (d < 0) printf("call - %d", id); else { printf("call %d %d", d, id); }
    for (int i = 0; i < s->parameters; i++) printf(" %d", a[i]);
    puts("");
    if (d >= 0) wrote(d);
}

static void memory(void) {
    int p = pointer(1), q = pointer(0), kind = upto(10);
    if (p < 0 || q < 0) return;
    uint64_t room = item_size(p) - REACH, have = item_size(q) - REACH;
    if (item_kind[p] == 3) room = 3 * REACH;
    if (item_kind[q] == 3) have = 3 * REACH;
    if (kind < 4) {
        int t = BOOL + upto(9), a = source(t);
        // Any byte can be read as an integer. A bool has to be 0 or 1.
        printf("store %d %llu %d\n", p, (unsigned long long)((next() >> 8) % (room - bytes(t) + 1)), a);
    } else if (kind < 8) {
        int d = target(integer());
        uint64_t k = (next() >> 8) % (have - bytes(types[d]) + 1);
        if (chance(50)) k = k / bytes(types[d]) * bytes(types[d]);
        printf("load %d %d %llu\n", d, q, (unsigned long long)k);
        wrote(d);
    } else if (kind == 8) {
        uint64_t n = 1 + (next() >> 8) % (chance(70) && room > 300 ? 300 : room);
        printf("zero %d %llu\n", p, (unsigned long long)n);
    } else {
        if (item_kind[p] == item_kind[q] && item_number[p] == item_number[q]) return;
        // A parameter may point into any item.
        if (item_kind[p] == 3 || item_kind[q] == 3) return;
        uint64_t most = room < have ? room : have;
        uint64_t n = 1 + (next() >> 8) % (chance(70) && most > 300 ? 300 : most);
        printf("copy %d %d %llu\n", p, q, (unsigned long long)n);
    }
}

// Another pointer into the same item: r is the base with offset 0.
static void arithmetic_on_pointers(void) {
    int d = -1;
    for (int tries = 0; tries < 40 && d < 0; tries++) {
        int r = parameters + upto(registers - parameters);
        if (types[r] == PTR && !fixed[r]) d = r;
    }
    if (d < 0) return;
    if (chance(20)) { int b = target(BOOL), p = pointer(0); if (p >= 0) { printf("%s %d %d %d\n", chance(50) ? "eq" : "ne", b, p, p); wrote(b); } return; }
    printf("addr %d %s %d 0\n", d, item_kind[d] == 0 ? "slot" : item_kind[d] == 1 ? "global" : "data", item_number[d]);
    wrote(d);
    if (chance(50)) { printf("offset %d %d %d\n", d, d, upto(REACH + 1)); return; }
    int i = target(U64), k = 1 + upto(8);
    printf("const %d %d\nindex %d %d %d %d\n", i, upto(REACH / 8 + 1), d, d, i, k);
    wrote(i);
    wrote(d);
}

static void faulting(void) {
    static const char *checked[] = {"add", "sub", "mul", "div", "rem"};
    static const char *shifts[] = {"shl", "shr", "shlw"};
    static const char *classes[] = {"bounds", "assertion", "precondition", "termination", "shift", "invariant"};
    int t = integer(), kind = upto(8);
    if (kind < 3) {
        int a = source(t), b = source(t), d = target(t);
        printf("%s %d %d %d\n", checked[upto(5)], d, a, b);
        wrote(d);
    } else if (kind == 3) {
        int a = source(t), d = target(t), b = source(U32);
        printf("%s %d %d %d\n", shifts[upto(3)], d, a, b);
        wrote(d);
    } else if (kind == 4) {
        int a = source(chance(10) ? BOOL : t), d = target(integer());
        printf("cast %d %d\n", d, a);
        wrote(d);
    } else if (kind == 5) {
        t = I8 + upto(4);
        int a = source(t), d = target(t);
        printf("neg %d %d\n", d, a);
        wrote(d);
    } else if (kind == 6) {
        int a = source(U64), b = source(U64);
        printf("bounds %d %d\n", a, b);
    } else {
        int a = source(t), b = source(t), c = target(BOOL);
        printf("ge %d %d %d\n", c, a, b);
        wrote(c);
        position();
        if (chance(50)) printf("check %d %s\n", c, classes[upto(6)]);
        else {
            c = source(BOOL);
            printf("check %d %s\n", c, classes[upto(6)]);
        }
    }
}

static void operation(void) {
    static const char *wrapping[] = {"addw", "subw", "mulw", "and", "or", "xor"};
    static const char *orders[] = {"eq", "ne", "lt", "le", "gt", "ge"};
    int kind = upto(100), t = integer();
    if (risky && chance(4)) { faulting(); return; }
    if (kind < 30) {
        int a = source(t), b = source(t), d = target(t);
        printf("%s %d %d %d\n", wrapping[upto(6)], d, a, b);
        wrote(d);
    } else if (kind < 36) {
        int a = source(t), d = target(t);
        printf("%s %d %d\n", chance(50) ? "not" : "move", d, a);
        wrote(d);
    } else if (kind < 40) constant(target(chance(20) ? BOOL : t));
    else if (kind < 48) {
        int a = source(chance(20) ? BOOL : t), d = target(integer());
        printf("castw %d %d\n", d, a);
        wrote(d);
    } else if (kind < 56) {
        int a = source(t), b = source(t), d = target(BOOL);
        printf("%s %d %d %d\n", orders[upto(6)], d, a, b);
        wrote(d);
    } else if (kind < 60) {
        // Safe shifts and divisions. They need a constant or a mask.
        int a = source(t), b = target(chance(50) ? U32 : t), d = target(t);
        if (types[b] == U32) {
            printf("const %d %d\n%s %d %d %d\n", b, upto(bits[t]), chance(50) ? "shlw" : "shr", d, b == a ? b : a, b);
            if (a == b && types[a] != t) abort();
        } else printf("const %d %d\n%s %d %d %d\n", b, chance(30) ? 1 << upto(7) : 1 + upto(100), chance(50) ? "div" : "rem", d, a, b);
        wrote(b);
        wrote(d);
    } else if (kind < 64) {
        int a = source(BOOL), b = source(BOOL), d = target(BOOL);
        static const char *logic[] = {"and", "or", "xor", "eq", "ne"};
        printf("%s %d %d %d\n", logic[upto(5)], d, a, b);
        wrote(d);
    } else if (kind < 80) memory();
    else if (kind < 88) arithmetic_on_pointers();
    else if (kind < 91) call();
    else if (kind < 94) print();
    else if (kind < 95) printf("str %d\n", upto(items));
    else position();
}

// Mix some or all readable values into a u64.
static int mix(int share) {
    int sum = target(U64), t = target(U64), k = target(U64);
    while (t == sum) t = target(U64);
    while (k == sum || k == t) k = target(U64);
    printf("const %d 7\n", sum);
    for (int r = 0; r < registers; r++) {
        if (r == sum || r == t || r == k || types[r] == PTR || !readable(r) || !chance(share)) continue;
        printf("castw %d %d\nconst %d 31\nmulw %d %d %d\naddw %d %d %d\n", t, r, k, sum, sum, k, sum, sum, t);
    }
    wrote(sum); wrote(t); wrote(k);
    return sum;
}

// Return any readable register of the type, a parameter if possible.
static int any(int t) {
    for (int r = 0; r < parameters; r++) if (types[r] == t && readable(r) && chance(60)) return r;
    return source(t);
}

static void function(const char *name, int helper, int size) {
    struct signature *s = &made[functions];
    memset(s, 0, sizeof *s);
    s->parameters = helper ? chance(20) ? upto(65) : upto(13) : 2;
    s->result = helper ? BOOL + upto(9) : U64;
    if (helper && chance(15)) s->result = VOID;
    memset(written, 0, sizeof written);
    memset(fixed, 0, sizeof fixed);
    memset(dominated, 0, sizeof dominated);
    recents = 0;
    for (int i = 0; i < 8; i++) recent[i] = MOST;
    parameters = s->parameters;
    slots = upto(5) ? 1 + upto(4) : 1 + upto(12);
    for (int i = 0; i < slots; i++) {
        slot_sizes[i] = (uint64_t)(5 * REACH + upto(100));
        if (chance(8)) slot_sizes[i] = (uint64_t)(4000 + upto(300));
        if (chance(3)) slot_sizes[i] = (uint64_t)(30000 + upto(40000));
        if (!helper && chance(1)) slot_sizes[i] = (uint64_t)(1000000 + upto(20000000));
    }
    registers = 0;
    for (int i = 0; i < parameters; i++) {
        types[registers] = helper ? chance(10) ? PTR : BOOL + upto(9) : U64;
        item_kind[registers] = 3;
        s->types[i] = types[registers++];
    }
    fuel = registers;
    types[registers++] = I64;
    for (int t = BOOL; t <= I64; t++) types[registers++] = t;
    for (int i = 0; i < 3; i++) types[registers++] = U64;
    item_kind[registers] = item_number[registers] = 0;
    types[registers++] = PTR;
    while (registers < size) {
        int r = registers++;
        types[r] = chance(20) ? PTR : BOOL + upto(9);
        item_kind[r] = chance(70) ? 0 : 1 + upto(2);
        item_number[r] = upto(item_kind[r] == 0 ? slots : item_kind[r] == 1 ? globals : items);
        fixed[r] = chance(25);
    }
    printf("func %d %s %d %s\nregs", functions, name, parameters, names[s->result]);
    for (int r = 0; r < registers; r++) printf(" %s", names[types[r]]);
    printf("\nslots");
    for (int i = 0; i < slots; i++) printf(" %llu", (unsigned long long)slot_sizes[i]);
    puts("");

    // The blocks first: every block after 0 follows an earlier one. Kind 0
    // jumps, 1 branches, 2 goes back a few times, 3 returns.
    int kind[BLOCKS], first[BLOCKS], second[BLOCKS], entered[BLOCKS] = {0};
    blocks = chance(20) ? 1 : 2 + upto(chance(30) ? BLOCKS - 2 : 8);
    for (int b = 0; b < blocks; b++) {
        int left = blocks - 1 - b;
        kind[b] = left == 0 ? 3 : upto(20) == 0 ? 3 : chance(40) ? 0 : b > 0 && chance(30) ? 2 : 1;
        first[b] = left ? chance(50) ? b + 1 : b + 1 + upto(left) : 0;
        second[b] = left ? chance(50) ? b + 1 : b + 1 + upto(left) : 0;
        if (kind[b] == 2) second[b] = 1 + upto(b);
        if (kind[b] < 3) { entered[first[b]] = 1; if (kind[b] == 1) entered[second[b]] = 1; }
    }
    // Dominators, by the usual equations. Nothing dominates a block that no
    // path reaches here, but every block may write any register.
    for (int b = 0; b < blocks; b++) for (int d = 0; d < blocks; d++) dominated[b][d] = b ? 1 : d == 0;
    for (int changed = 1; changed;) {
        changed = 0;
        for (int b = 1; b < blocks; b++) for (int d = 0; d < blocks; d++) {
            if (!dominated[b][d] || d == b) continue;
            for (int from = 0; from < blocks; from++) {
                int leads = kind[from] < 3 && (first[from] == b || (kind[from] > 0 && second[from] == b));
                if (leads && !dominated[from][d]) { dominated[b][d] = 0; changed = 1; break; }
            }
        }
    }
    // An unreachable block may read everything. Let it read less.
    for (int b = 1; b < blocks; b++) if (!entered[b]) for (int d = b + 1; d < blocks; d++) dominated[b][d] = 0;

    // The place of every block. Block 0 stays the first.
    int place[BLOCKS];
    char *texts[BLOCKS];
    size_t sizes[BLOCKS];
    for (int b = 0; b < blocks; b++) place[b] = b;
    if (chance(50)) for (int b = blocks - 1; b > 1; b--) {
        int c = 1 + upto(b), old = place[b];
        place[b] = place[c];
        place[c] = old;
    }

    for (int r = 0; r < parameters; r++) written[0][r] = 1;
    for (now = 0; now < blocks; now++) {
        out = open_memstream(&texts[place[now]], &sizes[place[now]]);
        if (!out) abort();
        recents = 0;
        for (int i = 0; i < 8; i++) recent[i] = MOST;
        printf("block %d\nat %d\n", place[now], upto(100000));
        if (now == 0) {
            int p = target(U64);
            (void)p;
            for (int i = 0; i < slots; i++) {
                int q = -1;
                for (int r = parameters; r < registers; r++) if (types[r] == PTR && item_kind[r] == 0 && item_number[r] == i && fixed[r] != 2) q = r;
                if (q < 0) { q = -1; for (int r = parameters; r < registers; r++) if (types[r] == PTR && !fixed[r]) q = r; }
                if (q < 0) abort();
                printf("addr %d slot %d 0\nzero %d %llu\n", q, i, q, (unsigned long long)slot_sizes[i]);
                // The fallback register belongs to another item.
                if (item_kind[q] == 0 && item_number[q] == i) { wrote(q); if (fixed[q]) fixed[q] = 2; }
                else written[0][q] = 0;
            }
            printf("const %d %d\n", fuel, 1 + upto(4));
            written[0][fuel] = 1;
            for (int r = parameters + 1; r < registers; r++)
                if (!fixed[r] && chance(30)) { if (types[r] != PTR) constant(r); else address(r); }
        }
        int count = upto(12) ? upto(12) : upto(60);
        if (size > 300) count += upto(40);
        while (count--) operation();
        if (kind[now] == 3) {
            if (s->result == VOID) { puts(chance(95) ? "ret -" : "trap unreachable"); }
            else if (chance(40)) printf("ret %d\n", any(s->result));
            else {
            int sum = mix(chance(50) ? 100 : 30);
            if (s->result == BOOL) { int c = target(BOOL), z = target(U64); printf("const %d 0\nne %d %d %d\nret %d\n", z, c, sum, z, c); }
            else if (s->result == U64) printf("ret %d\n", sum);
            else { int d = target(s->result); printf("castw %d %d\nret %d\n", d, sum, d); }
            }
        } else if (kind[now] == 2) {
            int one = target(I64), c = target(BOOL);
            printf("const %d 1\nsubw %d %d %d\nconst %d 0\ngt %d %d %d\nbranch %d %d %d\n", one, fuel, fuel, one, one, c, fuel, one, c, place[second[now]], place[first[now]]);
        } else if (kind[now] == 1) {
            int c = source(BOOL);
            printf("branch %d %d %d\n", c, place[first[now]], place[second[now]]);
        } else printf("jump %d\n", place[first[now]]);
        fclose(out);
    }
    out = stdout;
    for (int b = 0; b < blocks; b++) {
        fwrite(texts[b], 1, sizes[b], out);
        free(texts[b]);
    }
    puts("endfunc");
    functions++;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    out = stdout;
    state = strtoull(argv[1], NULL, 10) * 0x9e3779b97f4a7c15 + 0x1234567;
    int cases = atoi(argv[2]);
    puts("flow 2");
    items = 5;
    for (int i = 0; i < items; i++) {
        item_sizes[i] = (uint64_t)(2 * REACH + upto(40));
        printf("data %d ", i);
        for (uint64_t k = 0; k < item_sizes[i]; k++) printf("%02x", 97 + upto(26));
        puts("");
    }
    globals = 4;
    for (int i = 0; i < globals; i++) {
        global_sizes[i] = 5 * REACH + upto(i == 3 ? 100000 : 50);
        printf("global %d %d\n", i, global_sizes[i]);
    }
    for (int n = 0; n < cases; n++) {
        char name[32];
        helpers_from = functions;
        risky = upto(3) == 0;
        int helpers = upto(4);
        while (helpers--) function("helper", 1, 30 + upto(60));
        snprintf(name, sizeof name, "case_%d", n);
        function(name, 0, chance(4) ? 1100 : 30 + upto(90));
    }
    printf("func %d main 0 void\nregs -\nslots -\nblock 0\nret -\nendfunc\nentry %d\nend\n", functions, functions);
    return 0;
}
