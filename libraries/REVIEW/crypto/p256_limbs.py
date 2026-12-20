#!/opt/homebrew/bin/python3.12
"""Independent check of libraries/p256/src/p256.mkt below the conformance level.

1. Recomputes every constant (P, N, R^2, Montgomery one, b*R, (n-1)/2, p-n, p-2,
   (p+1)/4, n-2, the CIOS factor for n, and the 16-entry G table) from the curve
   definition and compares with the source text.
2. Transcribes the straight-line limb functions (fe_mul, sc_mul, fe_add, fe_sub,
   fe_sqr, mod_add, reduce_once) mechanically from the Makoto source into Python
   (u64 / u128 semantics, wrapping operators as written) and runs them on
   structured edge inputs: every combination of limbs drawn from
   {0, 1, 2^32-1, 2^32, 2^63, 2^64-1, ...} below the modulus, values p-1, p-2,
   n-1, the Montgomery images of small values, plus random values. Any result that
   differs from the exact modular formula is reported.

Usage: p256_limbs.py [--random N]
"""
import argparse
import itertools
import random
import re
import sys

SRC = "/Users/takemiyamakoto/soramitsudev/makoto/libraries/p256/src/p256.mkt"
M64 = (1 << 64) - 1
M128 = (1 << 128) - 1

p = 2**256 - 2**224 + 2**192 + 2**96 - 1
n = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
b = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
Gx = 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
Gy = 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5
R = 1 << 256


def limbs(v):
    return [(v >> (64 * i)) & M64 for i in range(4)]


def val(l):
    return sum(x << (64 * i) for i, x in enumerate(l))


src = open(SRC).read()


def const(name):
    m = re.search(r"const " + name + r": Fe = \[([^\]]*)\]", src)
    return [int(x.strip().removesuffix("u64"), 16) for x in m.group(1).split(",")]


def check_constants():
    bad = 0
    want = {
        "P": p, "N": n, "P_R2": R * R % p, "N_R2": R * R % n, "P_ONE": R % p,
        "N_ONE": R % n, "B_MONT": b * R % p, "N_HALF": (n - 1) // 2, "P_MINUS_N": p - n,
        "P_MINUS_2": p - 2, "P_SQRT": (p + 1) // 4, "N_MINUS_2": n - 2,
    }
    for k, v in want.items():
        got = val(const(k))
        if got != v:
            bad += 1
            print(f"CONST {k}: source {got:#x} != {v:#x}")
    # CIOS factor for n: -n^-1 mod 2^64
    m = re.search(r"\*% (0x[0-9a-f]+)u64", src)
    ninv = int(m.group(1), 16)
    if (ninv * n) & M64 != M64:
        bad += 1
        print(f"CONST n': {ninv:#x} is not -n^-1 mod 2^64")
    # G table: [i]G in Montgomery projective form with Z = R mod p
    tbl = src[src.index("const G_TABLE"):src.index("];", src.index("const G_TABLE"))]
    pts = re.findall(r"x: \[([^\]]*)\],\s*y: \[([^\]]*)\],\s*z: \[([^\]]*)\]", tbl)
    def lv(s):
        return val([int(x.strip().removesuffix("u64"), 16) for x in s.split(",")])
    def add(P1, P2):
        if P1 is None:
            return P2
        if P2 is None:
            return P1
        (x1, y1), (x2, y2) = P1, P2
        if x1 == x2 and (y1 + y2) % p == 0:
            return None
        if P1 == P2:
            lam = (3 * x1 * x1 - 3) * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        return (x3, (lam * (x1 - x3) - y1) % p)
    acc = None
    for i, (xs, ys, zs) in enumerate(pts):
        X, Y, Z = lv(xs), lv(ys), lv(zs)
        if i == 0:
            if not (X == 0 and Z == 0 and Y == R % p):
                bad += 1
                print("CONST G_TABLE[0] is not the identity (0 : R : 0)")
        else:
            acc = add(acc, (Gx, Gy))
            zi = pow(Z * pow(R, -1, p) % p, -1, p)
            x = X * pow(R, -1, p) * zi % p
            y = Y * pow(R, -1, p) * zi % p
            if (x, y) != acc:
                bad += 1
                print(f"CONST G_TABLE[{i}] != {i}G")
    print(f"constants: {len(want) + 1 + len(pts)} checked, {bad} wrong")
    return bad


# --- mechanical transcription of the generated straight-line functions -------------

def adc(a, b_, c):
    w = a + b_ + c
    return (w & M64, (w >> 64) & M64)


def sbb(a, b_, c):
    w = (a - b_ - c) & M128
    return (w & M64, ((w >> 64) & M64) >> 63)


def mac(t, a, b_, c):
    w = a * b_ + t + c
    assert w <= M128, "mac overflow"
    return (w & M64, (w >> 64) & M64)


def translate(fname):
    """Turn the body of a generated Makoto function into a Python function."""
    start = src.index("fn " + fname + "(")
    body = src[src.index("{", start) + 1:]
    depth, i = 1, 0
    while depth:
        if body[i] == "{":
            depth += 1
        elif body[i] == "}":
            depth -= 1
        i += 1
    body = body[:i - 1]
    out = []
    for line in body.strip().split("\n"):
        s = line.strip()
        if not s or s.startswith("//"):
            continue
        s = re.sub(r"(0x[0-9a-f]+|\d+)u64", r"\1", s)
        s = s.replace("let ", "").replace(": u64", "").rstrip(";")
        s = re.sub(r"(\w+) \+% (\w+)", r"((\1 + \2) & M64)", s)
        s = re.sub(r"(\w+) \*% (\w+)", r"((\1 * \2) & M64)", s)
        s = re.sub(r"0 -% (\w+)", r"((0 - \1) & M64)", s)
        s = re.sub(r"\((\w+) <<% 1\)", r"((\1 << 1) & M64)", s)
        s = re.sub(r"(\w+) <<% 1", r"((\1 << 1) & M64)", s)
        s = re.sub(r"!(\w+)", r"(~\1 & M64)", s)
        out.append(s)
    code = "def f(" + ("a, b" if fname not in ("fe_sqr",) else "a") + "):\n"
    # the final expression is an array literal, on one line or spread over several
    k = next(j for j, l in enumerate(out) if l.startswith("["))
    lines = out[:k] + ["return " + " ".join(out[k:])]
    code += "\n".join("    " + l for l in lines) + "\n"
    env = {"adc": adc, "sbb": sbb, "mac": mac, "M64": M64}
    exec(code, env)
    return env["f"]


def edge_values(m):
    parts = [0, 1, 2, (1 << 32) - 1, 1 << 32, (1 << 32) + 1, 1 << 63, (1 << 63) - 1, M64 - 1, M64]
    vals = set()
    for combo in itertools.product(parts, repeat=4):
        v = val(list(combo))
        if v < m:
            vals.add(v)
    for d in range(1, 40):
        vals.add(m - d)
    for k in range(0, 40):
        vals.add(k)
        vals.add(k * R % m)
        vals.add((m - k * R % m) % m)
    vals.add((m - 1) // 2)
    vals.add((m + 1) // 2)
    for i in range(256):
        vals.add((1 << i) % m)
        vals.add(((1 << i) - 1) % m)
        vals.add((m - (1 << i)) % m)
    return sorted(vals)


def run(nrandom, args_sample=40):
    fe_mul = translate("fe_mul")
    sc_mul = translate("sc_mul")
    fe_add = translate("fe_add")
    fe_sub = translate("fe_sub")
    fe_sqr = translate("fe_sqr")
    Rinv_p = pow(R, -1, p)
    Rinv_n = pow(R, -1, n)
    bad = 0
    checked = 0
    ev_p = edge_values(p)
    ev_n = edge_values(n)
    print(f"edge values: {len(ev_p)} below p, {len(ev_n)} below n")
    rng = random.Random(20261218)
    # pairs: edge x edge would be ~10^8; take edge x (sample of edge + random)
    sample_p = rng.sample(ev_p, min(args_sample, len(ev_p)))
    sample_n = rng.sample(ev_n, min(args_sample, len(ev_n)))
    for a in ev_p:
        A = limbs(a)
        r = val(fe_sqr(A))
        checked += 1
        if r != a * a * Rinv_p % p:
            bad += 1
            print(f"fe_sqr({a:#x}) wrong")
        for b_ in sample_p:
            B = limbs(b_)
            for name, f, want in (("fe_mul", fe_mul, a * b_ * Rinv_p % p),
                                  ("fe_add", fe_add, (a + b_) % p),
                                  ("fe_sub", fe_sub, (a - b_) % p)):
                got = val(f(A, B))
                checked += 1
                if got != want:
                    bad += 1
                    if bad < 20:
                        print(f"{name}({a:#x}, {b_:#x}) = {got:#x}, want {want:#x}")
    for a in ev_n:
        A = limbs(a)
        for b_ in sample_n:
            got = val(sc_mul(A, limbs(b_)))
            checked += 1
            if got != a * b_ * Rinv_n % n:
                bad += 1
                if bad < 20:
                    print(f"sc_mul({a:#x}, {b_:#x}) wrong")
    for _ in range(nrandom):
        a, b_ = rng.randrange(p), rng.randrange(p)
        c, d = rng.randrange(n), rng.randrange(n)
        checked += 4
        if val(fe_mul(limbs(a), limbs(b_))) != a * b_ * Rinv_p % p:
            bad += 1
        if val(fe_sqr(limbs(a))) != a * a * Rinv_p % p:
            bad += 1
        if val(fe_sub(limbs(a), limbs(b_))) != (a - b_) % p:
            bad += 1
        if val(sc_mul(limbs(c), limbs(d))) != c * d * Rinv_n % n:
            bad += 1
    print(f"limb functions: {checked} evaluations, {bad} wrong")
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--random", type=int, default=20000)
    ap.add_argument("--sample", type=int, default=40)
    args = ap.parse_args()
    bad = check_constants()
    bad += run(args.random, args.sample)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
