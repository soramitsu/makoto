/* Every integer operator, negation, complement and cast of the nine types up to
 * 64 bits, on run-time operands, against exact 128-bit arithmetic. Function 40*t+o
 * takes and returns uint64_t. Its operands are the low bits of the arguments, and
 * its result is extended from the type of the result. A checked unit must fault
 * exactly where the exact result has no value of its type. */
__extension__ typedef __int128 wide;
__extension__ typedef unsigned __int128 uwide;
static uint64_t (*const words[])(uint64_t, uint64_t) = { WORDS };
enum { ADD, SUB, MUL, ADDW, SUBW, MULW, DIV, REM, SHL, SHLW, SHR, AND, OR, XOR, EQ, NE, LT, LE, GT, GE, NEG, NOT, CAST };
static const struct { int bits, sign; } types[9] = {{8,1},{16,1},{32,1},{64,1},{8,0},{16,0},{32,0},{64,0},{64,0}};
static wide low(int t) { return types[t].sign ? -((wide)1 << (types[t].bits - 1)) : 0; }
static wide high(int t) { return ((wide)1 << (types[t].bits - types[t].sign)) - 1; }
static int contains(int t, wide x) { return x >= low(t) && x <= high(t); }
/* The value of the type with the low bits of x. */
static wide wrap(int t, uwide x) {
    const uwide size = (uwide)1 << types[t].bits;
    x &= size - 1;
    return types[t].sign && x >> (types[t].bits - 1) ? (wide)x - (wide)size : (wide)x;
}
/* The status of the fault of the exact operation, or 0 and its value in *r. After a
 * fault *r is the value of a release and *known tells whether there is one. */
static int model(int t, int op, wide a, wide b, wide *r, int *known) {
    const int bits = types[t].bits, shift = op == SHL || op == SHLW || op == SHR;
    *known = 1;
    *r = 0;
    if (op >= CAST) {
        const int to = (op - CAST) / 2;
        *r = wrap(to, (uwide)a);
        return (op - CAST) % 2 || contains(to, a) ? 0 : 102;
    }
    if (op == NEG) {
        *r = types[t].sign ? wrap(t, -(uwide)a) : wrap(t, ~(uwide)a);
        *known = 0;
        return !types[t].sign || contains(t, -a) ? 0 : 102;
    }
    if (shift && b >= bits) {
        if (op == SHR) *r = a >> (b % bits);
        else *known = 0;
        return 104;
    }
    switch (op) {
        case ADD: *r = wrap(t, (uwide)(a + b)); return contains(t, a + b) ? 0 : 102;
        case SUB: *r = wrap(t, (uwide)(a - b)); return contains(t, a - b) ? 0 : 102;
        case MUL: {
            wide product;
            const int lost = __builtin_mul_overflow(a, b, &product) || !contains(t, product);
            *r = lost ? 0 : product;
            *known = !lost;
            return lost ? 102 : 0;
        }
        case ADDW: *r = wrap(t, (uwide)(a + b)); return 0;
        case SUBW: *r = wrap(t, (uwide)(a - b)); return 0;
        case MULW: *r = wrap(t, (uwide)a * (uwide)b); return 0;
        case DIV: case REM:
            if (b == 0) return 103;
            if (types[t].sign && a == low(t) && b == -1) {
                *r = op == DIV ? a : 0;
                return 103;
            }
            *r = op == DIV ? a / b : a % b;
            return 0;
        case SHL: {
            const wide scaled = (wide)((uwide)a << b);
            const int lost = !contains(t, scaled);
            *r = lost ? 0 : scaled;
            *known = !lost;
            return lost ? 102 : 0;
        }
        case SHLW: *r = wrap(t, (uwide)a << b); return 0;
        case SHR: *r = a >> b; return 0;
        case AND: *r = a & b; return 0;
        case OR: *r = a | b; return 0;
        case XOR: *r = a ^ b; return 0;
        case NOT: *r = wrap(t, ~(uwide)a); return 0;
        case EQ: *r = a == b; return 0;
        case NE: *r = a != b; return 0;
        case LT: *r = a < b; return 0;
        case LE: *r = a <= b; return 0;
        case GT: *r = a > b; return 0;
        case GE: *r = a >= b; return 0;
    }
    abort();
}
static wide lhs[4096], rhs[512];
static int lhses, rhses;
static void add(int t, wide x) {
    for (int d = -1; d <= 1; d++) if (contains(t, x + d)) {
        int k = 0;
        while (k < lhses && lhs[k] != x + d) k++;
        if (k == lhses) lhs[lhses++] = x + d;
    }
}
static void inputs(int t, int op) {
    const int bits = types[t].bits;
    const wide some[] = {low(t), high(t), low(t) / 2, high(t) / 2, -7, -3, -1, 0, 1, 3, 7,
        (wide)1 << (bits / 2), -((wide)1 << (bits / 2)), 0xaaaa, 0x5555};
    lhses = 0;
    rhses = 0;
    for (size_t i = 0; i < sizeof some / sizeof *some; i++) add(t, some[i]);
    if (op >= CAST) {
        const int to = (op - CAST) / 2;
        if (bits == 8) for (wide x = low(t); x <= high(t); x++) add(t, x);
        add(t, low(to));
        add(t, high(to));
    }
    if (op >= NEG) { rhs[rhses++] = 0; return; }
    if (op == SHL || op == SHLW || op == SHR) {
        const wide counts[] = {0, 1, bits / 2, bits - 1, bits, bits + 1, UINT32_MAX};
        for (int i = 0; i < 7; i++) rhs[rhses++] = counts[i];
        if (op == SHR && types[t].sign) {
            for (int k = 0; k < bits; k++) rhs[rhses++] = k;
            if (bits == 8) for (wide x = low(t); x <= high(t); x++) add(t, x);
        }
        for (int i = 0; i < rhses; i++) if (rhs[i] < bits) {
            add(t, low(t) >> rhs[i]);
            add(t, high(t) >> rhs[i]);
        }
        return;
    }
    if (op == MUL && types[t].sign) {
        const wide divisors[] = {-17, -3, -2, -1, 2, 3, 17};
        for (int i = 0; i < 7; i++) {
            add(t, low(t) / divisors[i]);
            add(t, high(t) / divisors[i]);
            add(t, divisors[i]);
        }
    }
    for (int i = 0; i < lhses; i++) rhs[rhses++] = lhs[i];
}
int main(void) {
    static volatile int status;
    static volatile uint64_t got;
    unsigned long cases = 0, faults = 0;
    if (sizeof words / sizeof *words != 360) return 1;
    for (int t = 0; t < 9; t++) for (int op = 0; op < 40; op++) {
        inputs(t, op);
        for (int i = 0; i < lhses; i++) for (int j = 0; j < rhses; j++) {
            wide want;
            int known;
            const int fault = model(t, op, lhs[i], rhs[j], &want, &known);
            got = 0;
#ifdef CHECKED
            status = setjmp(fault_exit);
            if (!status) got = words[40 * t + op]((uint64_t)lhs[i], (uint64_t)rhs[j]);
            known = !fault;
#else
            status = fault;
            got = words[40 * t + op]((uint64_t)lhs[i], (uint64_t)rhs[j]);
#endif
            cases++;
            faults += fault != 0;
            if (status != fault || (known && got != (uint64_t)want)) {
                fprintf(stderr, "type %d operator %d: %llx %llx gives %llx, status %d instead of %llx, status %d\n", t, op,
                    (unsigned long long)lhs[i], (unsigned long long)rhs[j], (unsigned long long)got, status,
                    (unsigned long long)want, fault);
                return 1;
            }
        }
    }
    /* The Rust test had 179581 cases, 16745 of them with a fault. These have a few more. */
    return cases < 179581 || faults < 16745;
}
