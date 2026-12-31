/* 128-bit division on run-time operands. The model is binary long division, which
 * needs no division routine of the platform either. */
static mk_u128 (*const divisions[])(mk_u128, mk_u128) = { DIVISIONS };
static void divide(mk_u128 a, mk_u128 b, mk_u128 *q, mk_u128 *r) {
    *q = *r = 0;
    for (int k = 128; k-- > 0;) {
        const int carry = (int)(*r >> 127);
        *r = *r << 1 | (a >> k & 1);
        if (carry || *r >= b) { *r -= b; *q |= (mk_u128)1 << k; }
    }
}
static unsigned long pairs;
static void check(mk_u128 a, mk_u128 b) {
    const mk_u128 top = (mk_u128)1 << 127;
    mk_u128 want[4] = {0, 0, 0, 0};
    const int zero = b == 0, lost = a == top && b == ~(mk_u128)0;
    if (!zero) {
        divide(a, b, want, want + 1);
        divide(a & top ? -a : a, b & top ? -b : b, want + 2, want + 3);
        if ((a ^ b) & top) want[2] = -want[2];
        if (a & top) want[3] = -want[3];
    }
    pairs++;
    for (int k = 0; k < 4; k++) {
        static volatile int status;
        static volatile mk_u128 x, y, got;
        const int fault = zero || (k > 1 && lost) ? 103 : 0;
        x = a;
        y = b;
        got = want[k];
#ifdef CHECKED
        status = setjmp(fault_exit);
        if (!status) got = divisions[k](x, y);
        if (fault) got = want[k];
#else
        status = fault;
        got = divisions[k](x, y);
#endif
        if (status != fault || got != want[k]) {
            fprintf(stderr, "division %d of pair %lu\n", k, pairs);
            exit(1);
        }
    }
}
int main(void) {
    const mk_u128 one = 1, most = ~(mk_u128)0;
    mk_u128 some[32] = {0, 1, 2, 3, 7, most};
    int count = 6;
    for (int k = 32; k < 128; k += 32) for (int d = -1; d <= 1; d++) some[count++] = (one << k) + (mk_u128)(__extension__ (__int128)d);
    for (int d = -1; d <= 1; d++) some[count++] = (one << 127) + (mk_u128)(__extension__ (__int128)d);
    for (int i = 0; i < count; i++) for (int j = 0; j < count; j++) check(some[i], some[j]);
    /* Each normalization distance and its immediate boundary. */
    for (int k = 32; k < 96; k++) { check(most, (one << k) + 1); check(most, (one << (k + 1)) - 1); }
    /* The high quotient estimate is one too large. */
    check((mk_u128)3 << 96, (one << 96) + 1);
    /* The high and the low trial digit need both corrections. */
    check((mk_u128)UINT64_C(0x5ccac9a7e4eb48a3) << 64 | UINT64_C(0x55123e4bf7c84173), UINT64_C(0x8105c77ffbbaaa30));
    check((mk_u128)UINT64_C(0x258b3ae9e4c1c4bc) << 64 | UINT64_C(0x7e3849dc8f13b217), (mk_u128)1 << 64 | UINT64_C(0x050e58e3c8a57864));
    for (int k = 0; k < 128; k++) {
        const mk_u128 bit = one << k, divisors[] = {bit - 1, bit, bit + 1, -bit};
        for (int i = 0; i < 4; i++) {
            const mk_u128 d = divisors[i], n[] = {0, 1, one << 64, one << 127, d, d * 2, most};
            for (int j = 0; j < 7; j++) check(n[j], d);
        }
    }
    mk_u128 seed = UINT64_C(0x63a553bf7828f0d3);
#define NEXT (seed ^= seed << 13, seed ^= seed >> 7, seed ^= seed << 17)
    for (int k = 0; k < 4096; k++) {
        const mk_u128 a = NEXT;
        const mk_u128 b = NEXT;
        check(a, b >> (k % 128));
    }
    return pairs < 8000;
}
