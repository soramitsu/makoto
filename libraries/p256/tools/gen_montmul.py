#!/usr/bin/env python3.12
"""Generates the straight-line Montgomery multiplications in src/p256.mkt.

The generic CIOS loop (mont_mul) is unrolled into named locals so that the emitted C has
no array indexing in the hot path. For p the reduction uses p0 = 2^64 - 1 and p2 = 0:
with inv = 1 the multiplier q is t0, t0 + q * p0 = t0 * 2^64, so the first carry is t0
and the p2 column is a plain addition. Squaring computes the 10 distinct word products,
doubles, adds the squares and reduces word by word the same way. Also prints the
constant table [0..15]G in Montgomery projective form (from conformance/p256_ref.py).

Run with no arguments; the functions replace the ones in src/p256.mkt of the same name
and the table replaces G_TABLE. No secret-dependent branch or index is generated.
"""

import os
import sys

P = 2**256 - 2**224 + 2**192 + 2**96 - 1
N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551


def limbs(v):
    return [(v >> (64 * i)) & (2**64 - 1) for i in range(4)]


class Gen:
    def __init__(self):
        self.lines = []
        self.n = 0

    def fresh(self):
        self.n += 1
        return "v%d" % self.n

    def emit(self, s):
        self.lines.append("    " + s)

    def pair(self, call):
        lo, hi = self.fresh(), self.fresh()
        self.emit("let (%s, %s) = %s;" % (lo, hi, call))
        return lo, hi


def montmul(name, doc, mod, inv, special_p):
    g = Gen()
    m = limbs(mod)
    out = ["/// %s" % doc, "fn %s(a: Fe, b: Fe) -> Fe {" % name]
    for i in range(4):
        g.emit("let a%d: u64 = a[%d];" % (i, i))
    for i in range(4):
        g.emit("let b%d: u64 = b[%d];" % (i, i))
    t = ["0u64"] * 5
    t5 = "0u64"
    for i in range(4):
        c = "0u64"
        for j in range(4):
            t[j], c = g.pair("mac(%s, a%d, b%d, %s)" % (t[j], j, i, c))
        t[4], t5 = g.pair("adc(%s, %s, 0u64)" % (t[4], c))
        if special_p:
            q = t[0]
            c = t[0]  # t0 + t0 * (2^64 - 1) = t0 * 2^64
        else:
            q = g.fresh()
            g.emit("let %s: u64 = %s *%% 0x%016xu64;" % (q, t[0], inv))
            _, c = g.pair("mac(%s, %s, 0x%016xu64, 0u64)" % (t[0], q, m[0]))
        nt = [None] * 5
        for j in range(1, 4):
            if special_p and m[j] == 0:
                nt[j - 1], c = g.pair("adc(%s, %s, 0u64)" % (t[j], c))
            else:
                nt[j - 1], c = g.pair("mac(%s, %s, 0x%016xu64, %s)" % (t[j], q, m[j], c))
        nt[3], c2 = g.pair("adc(%s, %s, 0u64)" % (t[4], c))
        top = g.fresh()
        g.emit("let %s: u64 = %s +%% %s;" % (top, t5, c2))
        nt[4] = top
        t = nt
    # conditional subtraction of the modulus
    borrow = "0u64"
    d = []
    for j in range(4):
        dj, borrow = g.pair("sbb(%s, 0x%016xu64, %s)" % (t[j], m[j], borrow))
        d.append(dj)
    _, keep = g.pair("sbb(%s, 0u64, %s)" % (t[4], borrow))
    mask = g.fresh()
    g.emit("let %s: u64 = 0u64 -%% %s;" % (mask, keep))
    g.emit("[")
    for j in range(4):
        g.emit("    (%s & %s) | (%s & !%s)," % (t[j], mask, d[j], mask))
    g.emit("]")
    out += g.lines
    out.append("}")
    return "\n".join(out)


def field_add_sub():
    p = limbs(P)
    g = Gen()
    out = ["/// (a + b) mod p for a, b < p (unrolled).", "fn fe_add(a: Fe, b: Fe) -> Fe {"]
    s, c = [], "0u64"
    for j in range(4):
        sj, c = g.pair("adc(a[%d], b[%d], %s)" % (j, j, c))
        s.append(sj)
    d, w = [], "0u64"
    for j in range(4):
        dj, w = g.pair("sbb(%s, 0x%016xu64, %s)" % (s[j], p[j], w))
        d.append(dj)
    _, keep = g.pair("sbb(%s, 0u64, %s)" % (c, w))
    mask = g.fresh()
    g.emit("let %s: u64 = 0u64 -%% %s;" % (mask, keep))
    g.emit("[")
    for j in range(4):
        g.emit("    (%s & %s) | (%s & !%s)," % (s[j], mask, d[j], mask))
    g.emit("]")
    out += g.lines + ["}", ""]
    g = Gen()
    out += ["/// (a - b) mod p for a, b < p (unrolled).", "fn fe_sub(a: Fe, b: Fe) -> Fe {"]
    d, w = [], "0u64"
    for j in range(4):
        dj, w = g.pair("sbb(a[%d], b[%d], %s)" % (j, j, w))
        d.append(dj)
    mask = g.fresh()
    g.emit("let %s: u64 = 0u64 -%% %s;" % (mask, w))
    o, c = [], "0u64"
    for j in range(4):
        addend = "0u64" if p[j] == 0 else ("%s" % mask if p[j] == 2**64 - 1 else "0x%016xu64 & %s" % (p[j], mask))
        oj, c = g.pair("adc(%s, %s, %s)" % (d[j], addend, c))
        o.append(oj)
    g.emit("[%s]" % ", ".join(o))
    out += g.lines + ["}"]
    return "\n".join(out)


def field_square():
    """a^2 / 2^256 mod p: 10 products, then separated reduction specialised for p."""
    p = limbs(P)
    g = Gen()
    out = ["/// Montgomery square a^2 / 2^256 mod p, for a < p (unrolled; 10 word products).",
           "fn fe_sqr(a: Fe) -> Fe {"]
    for i in range(4):
        g.emit("let a%d: u64 = a[%d];" % (i, i))
    t = ["0u64"] * 9
    # off-diagonal products a_i a_j, i < j
    for i in range(3):
        c = "0u64"
        for j in range(i + 1, 4):
            t[i + j], c = g.pair("mac(%s, a%d, a%d, %s)" % (t[i + j], i, j, c))
        t[i + 4] = c
    # double t[1..7)
    top = g.fresh()
    g.emit("let %s: u64 = %s >> 63;" % (top, t[6]))
    nt = list(t)
    nt[7] = top
    for k in range(6, 1, -1):
        v = g.fresh()
        g.emit("let %s: u64 = (%s <<%% 1) | (%s >> 63);" % (v, t[k], t[k - 1]))
        nt[k] = v
    v = g.fresh()
    g.emit("let %s: u64 = %s <<%% 1;" % (v, t[1]))
    nt[1] = v
    t = nt
    # add the squares a_i^2 at 2i, 2i + 1
    carry = "0u64"
    for i in range(4):
        lo, hi = g.pair("mac(0u64, a%d, a%d, 0u64)" % (i, i))
        t[2 * i], c = g.pair("adc(%s, %s, %s)" % (t[2 * i], lo, carry))
        t[2 * i + 1], carry = g.pair("adc(%s, %s, %s)" % (t[2 * i + 1], hi, c))
    t[8] = "0u64"
    # reduction: q = t[i] (inv = 1); t[i] + q * p0 = q * 2^64
    for i in range(4):
        q = t[i]
        c = q
        t[i + 1], c = g.pair("mac(%s, %s, 0x%016xu64, %s)" % (t[i + 1], q, p[1], c))
        t[i + 2], c = g.pair("adc(%s, %s, 0u64)" % (t[i + 2], c))
        t[i + 3], c = g.pair("mac(%s, %s, 0x%016xu64, %s)" % (t[i + 3], q, p[3], c))
        for k in range(i + 4, 8):
            t[k], c = g.pair("adc(%s, %s, 0u64)" % (t[k], c))
        v = g.fresh()
        g.emit("let %s: u64 = %s +%% %s;" % (v, t[8], c))
        t[8] = v
    r = t[4:8]
    d, w = [], "0u64"
    for j in range(4):
        dj, w = g.pair("sbb(%s, 0x%016xu64, %s)" % (r[j], p[j], w))
        d.append(dj)
    _, keep = g.pair("sbb(%s, 0u64, %s)" % (t[8], w))
    mask = g.fresh()
    g.emit("let %s: u64 = 0u64 -%% %s;" % (mask, keep))
    g.emit("[")
    for j in range(4):
        g.emit("    (%s & %s) | (%s & !%s)," % (r[j], mask, d[j], mask))
    g.emit("]")
    out += g.lines + ["}"]
    return "\n".join(out)


def g_table():
    import p256_ref as ref  # noqa
    R = 2**256
    rows = []
    for i in range(16):
        if i == 0:
            x, y, z = 0, R % P, 0
        else:
            pt = ref.scalar_mult(i, ref.G)
            x, y, z = pt[0] * R % P, pt[1] * R % P, R % P
        f = lambda v: "[" + ", ".join("0x%016xu64" % w for w in limbs(v)) + "]"
        rows.append("    Point {\n        x: %s,\n        y: %s,\n        z: %s,\n    }," % (f(x), f(y), f(z)))
    return "/// [i]G for i = 0..15 in Montgomery projective form ([0]G is the identity).\nconst G_TABLE: [Point; 16] = [\n" + "\n".join(rows) + "\n];"


def window_chain(e, w=4):
    """Left-to-right sliding-window exponentiation schedule for a public exponent e:
    a list of ('init', j), ('sqr', count) and ('mul', j) steps, j odd."""
    bits = bin(e)[2:]
    i, ops, first = 0, [], True
    while i < len(bits):
        if bits[i] == "0":
            ops.append(["sqr", 1])
            i += 1
            continue
        j = min(w, len(bits) - i)
        while bits[i + j - 1] == "0":
            j -= 1
        val = int(bits[i:i + j], 2)
        if first:
            ops.append(["init", val])
            first = False
        else:
            ops.append(["sqr", j])
            ops.append(["mul", val])
        i += j
    merged = []
    for op in ops:
        if op[0] == "sqr" and merged and merged[-1][0] == "sqr":
            merged[-1][1] += op[1]
        else:
            merged.append(op)
    # the schedule must compute exactly a^e
    acc = None
    for kind, v in merged:
        if kind == "init":
            acc = v
        elif kind == "sqr":
            acc <<= v
        else:
            acc += v
    assert acc == e
    return merged


def inversion(name, doc, e, mul, sqr_n, sqr):
    ops = window_chain(e)
    top = max(v for kind, v in ops if kind in ("init", "mul"))
    out = ["/// %s" % doc, "fn %s(a: Fe) -> Fe {" % name]
    out.append("    let x1: Fe = a;")
    if top > 1:
        out.append("    let x2: Fe = %s(a);" % sqr)
        prev = 1
        for j in range(3, top + 1, 2):
            out.append("    let x%d: Fe = %s(x%d, x2);" % (j, mul, prev))
            prev = j
    for kind, v in ops:
        if kind == "init":
            out.append("    let mut acc: Fe = x%d;" % v)
        elif kind == "sqr":
            out.append("    acc = %s(acc, %dusize);" % (sqr_n, v))
        else:
            out.append("    acc = %s(acc, x%d);" % (mul, v))
    out.append("    acc")
    out.append("}")
    return "\n".join(out)


def inversions():
    return "\n".join([
        "// GENERATED by tools/gen_montmul.py (fe_invert, sc_invert_core): begin",
        inversion("fe_invert",
                  "a^(p-2) = a^-1 for a in the Montgomery domain (0 for 0): a fixed sliding-window\n"
                  "/// chain for the public exponent p - 2; no branch other than the public squaring counts.",
                  P - 2, "fe_mul", "fe_sqr_n", "fe_sqr"),
        "",
        inversion("sc_invert_core",
                  "x^(n-2) for x = aR mod n, the Montgomery form of a^-1: a fixed sliding-window\n"
                  "/// chain for the public exponent n - 2; no branch other than the public squaring counts.",
                  N - 2, "sc_mul", "sc_sqr_n", "sc_sqr"),
        "// GENERATED by tools/gen_montmul.py (fe_invert, sc_invert_core): end",
    ])


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.path.join(here, "..", "conformance"))
    print("// GENERATED by tools/gen_montmul.py: begin")
    print(montmul("fe_mul", "Montgomery product a * b / 2^256 mod p, for a, b < p (CIOS, unrolled).",
                  P, 1, True))
    print()
    print(field_square())
    print()
    print(field_add_sub())
    print()
    ninv = (-pow(N, -1, 2**64)) % 2**64
    print(montmul("sc_mul", "Montgomery product a * b / 2^256 mod n, for a, b < n (CIOS, unrolled).",
                  N, ninv, False))
    print("// GENERATED by tools/gen_montmul.py: end")
    print()
    print(g_table())
    print()
    print(inversions())


if __name__ == "__main__":
    main()
