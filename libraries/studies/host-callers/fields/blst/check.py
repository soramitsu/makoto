"""Exercise the blst public C library and compare its field arithmetic with Python integers."""
import argparse
from collections import Counter
import ctypes as ct
import hashlib
from itertools import product
import json
from pathlib import Path
from random import Random
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
FIXTURE_SHA256 = "168d6d7bdeb87d3b91c4887dbb5e62d8bbdffbe58a43f87307bfc5f4a1d4c6a8"
PREFIX = "makoto_4blst_10bls_min_pk_"
DST = b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_"
X = -0xD201000000010000
P = (X - 1)**2 * (X**4 - X**2 + 1) // 3 + X
R = 1 << 384
R_INV = pow(R, -1, P)
MAX = (1 << 64) - 1
U8, U32, U64 = ct.c_uint8, ct.c_uint32, ct.c_uint64
Key, Digest, Signature, Wide = U8 * 48, U8 * 32, U8 * 96, U8 * 256


class Slice(ct.Structure):
    _fields_ = [("data", ct.c_void_p), ("len", U64)]

    def __init__(self, data, word=U8):
        self.buffer = (word * len(data))(*data)
        super().__init__(ct.addressof(self.buffer), len(data))


class Roster(ct.Structure):
    _fields_ = [("x", U64 * 372), ("y", U64 * 372), ("count", U64)]


class Fp(ct.Structure):
    _fields_ = [("digits", U32 * 12)]

    @staticmethod
    def encode(n):
        return Fp((U32 * 12)(*((n >> (32 * i)) & 0xffffffff for i in range(12))))

    def decode(self):
        return sum(d << (32 * i) for i, d in enumerate(self.digits))


Tower = Fp * 12


def field_probes(core, source):
    # The emitted translation unit uses static mk_fnN functions in Core order.
    # Put test-only adapters after that source, leaving the public exports untouched.
    names = {f["name"]["name"]: f"mk_fn{i}" for i, f in enumerate(core["fns"])
             if f["name"]["module"] == "bls_min_pk"}
    tower = re.search(r"static (mk_s\d+) " + names["frobenius"] + r"\(\1 v0\);", source)
    if not tower:
        raise ValueError("unexpected Core or C type for bls_min_pk::frobenius")
    code = f"""
typedef {tower[1]} tower;
_Static_assert(sizeof(tower) == 12 * 48, "Fp12 size");
void probe_f12_mul(tower *x, tower *y, tower *out) {{ *out = {names['f12_mul']}(*x, *y); }}
"""
    for name in ("f12_sq", "frobenius", "frobenius_squared"):
        code += f"void probe_{name}(tower *x, tower *out) {{ *out = {names[name]}(*x); }}\n"
    code += """
typedef mk_a12_uint32_t fp;
_Static_assert(sizeof(fp) == 48, "Fp size");
"""
    for name in ("ge", "diff", "plus", "sub", "mul"):
        ret = "uint8_t" if name == "ge" else "fp"
        code += f"{ret} probe_{name}(fp a, fp b) {{ return {names[name]}(a, b); }}\n"
    return code + f"""
uint64_t probe_multiply_digit(uint32_t a, uint32_t b, uint32_t d, uint32_t c) {{
    return {names['multiply_digit']}(a, b, d, c);
}}
fp probe_field_from_wide(mk_a256_uint8_t *s, uint64_t at) {{
    return {names['field_from_wide']}(s, at);
}}
void probe_expand(mk_slice_uint8_t *m, uint64_t n, mk_slice_uint8_t *dst,
                  mk_slice_uint8_t *aug, mk_a256_uint8_t *out) {{
    *out = {names['expand']}(m, n, dst, aug);
}}
"""


def compile_library(work, module, core, cc):
    header, source = module["header"], module["source"]
    roster = re.search(r"\b(makoto_4blst_s\d+) " + PREFIX + r"empty_roster\(void\);", header)
    if not roster:
        raise ValueError("missing public blst::bls_min_pk roster ABI")
    (work / "module.c").write_text(source + "\n" + field_probes(core, source))
    (work / "module.h").write_text(header)
    # Use the real generated header for the large struct return, checking layout
    # before passing a pointer back to Python. This also tests header linkage.
    (work / "roster.c").write_text(f"""
#include "module.h"
typedef {roster[1]} roster;
_Static_assert(sizeof(roster) == {ct.sizeof(Roster)} &&
               offsetof(roster, f0) == {Roster.x.offset} &&
               offsetof(roster, f1) == {Roster.y.offset} &&
               offsetof(roster, f2) == {Roster.count.offset}, "roster layout");
void init_roster(roster *out) {{ *out = {PREFIX}empty_roster(); }}
""")
    output = work / "library.so"
    link = "-dynamiclib" if sys.platform == "darwin" else "-shared"
    subprocess.run([cc, "-std=c11", "-O2", "-fPIC", link, "-Werror=incompatible-pointer-types",
                    "module.c", "roster.c", "-o", str(output)], cwd=work, check=True)
    return ct.CDLL(str(output))


def bind(lib):
    p = ct.POINTER
    s, k, d, g, r = map(p, (Slice, Key, Digest, Signature, Roster))

    def install(name, returns, *args, prefix=PREFIX):
        f = getattr(lib, prefix + name)
        f.argtypes = list(args)
        f.restype = returns
        setattr(lib, name, f)

    install("valid_key", U8, k)
    install("verify_aggregate", U8, s, U64, d, g)
    install("verify", U8, k, s, g, s, s)
    install("verify_prefix", U8, k, s, U64, g, s, s)
    install("verify_groups", U8, s, U64, s, U64, s, U64, g)
    install("init_roster", None, r, prefix="")
    install("push_key", U8, r, k)
    install("verify_selected", U8, r, s, U64, d, g)
    for name in ("ge", "diff", "plus", "sub", "mul"):
        install(name, U8 if name == "ge" else Fp, Fp, Fp, prefix="probe_")
    install("f12_mul", None, p(Tower), p(Tower), p(Tower), prefix="probe_")
    for name in ("f12_sq", "frobenius", "frobenius_squared"):
        install(name, None, p(Tower), p(Tower), prefix="probe_")
    install("multiply_digit", U64, U32, U32, U32, U32, prefix="probe_")
    install("field_from_wide", Fp, p(Wide), U64, prefix="probe_")
    install("expand", None, s, U64, s, s, p(Wide), prefix="probe_")


def expect(counts, category, label, actual, expected):
    if actual != expected:
        raise ValueError(f"{category} {label} returned {actual!r}, expected {expected!r}")
    counts[category] += 1


def check_arithmetic(lib, counts):
    rng = Random(0xB15381)
    edges = [0, 1, 2**31, 2**32 - 2, 2**32 - 1]
    for a, b, d, c in product(edges, repeat=4):
        expect(counts, "digit", (a, b, d, c), lib.multiply_digit(a, b, d, c), a*b + d + c)
    boundary = {0, 1, P - 1, P - 2, P // 2, R % P, R**2 % P}
    for i in range(1, 12):
        for step in (-1, 0, 1):
            n = (1 << (32 * i)) + step
            boundary.update((n, P - n))
    pairs = list(product(sorted(boundary), repeat=2))
    pairs.extend((rng.randrange(P), rng.randrange(P)) for _ in range(2048))
    for a, b in pairs:
        x, y = Fp.encode(a), Fp.encode(b)
        expect(counts, "ge", (a, b), lib.ge(x, y), a >= b)
        expect(counts, "diff", (a, b), lib.diff(x, y).decode(), (a - b) % R)
        expect(counts, "plus", (a, b), lib.plus(x, y).decode(), (a + b) % P)
        expect(counts, "sub", (a, b), lib.sub(x, y).decode(), (a - b) % P)
        expect(counts, "mul", (a, b), lib.mul(x, y).decode(), a * b * R_INV % P)
    for data in [bytes(256), b"\xff" * 256, bytes(range(256)), rng.randbytes(256)]:
        wide = Wide.from_buffer_copy(data)
        for at in range(193):
            expected = int.from_bytes(data[at:at + 64], "big") * R % P
            expect(counts, "field_from_wide", (data[:4], at),
                   lib.field_from_wide(wide, at).decode(), expected)


# Model Fp12 directly as polynomials in w, with i = w^6 - 1 and i^2 = -1.
# Makoto instead groups the coefficients into a tower of Fp2 and Fp6.
def poly_mul(a, b):
    c = [0] * 23
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    for k in range(22, 11, -1):
        c[k - 6] += 2 * c[k]
        c[k - 12] -= 2 * c[k]
    return [x % P for x in c[:12]]


def as_tower(a):
    digits = []
    for i in [0, 2, 4, 1, 3, 5]:
        digits.extend([Fp.encode((a[i]+a[i+6]) * R % P), Fp.encode(a[i+6] * R % P)])
    return Tower(*digits)


def check_extension(lib, counts):
    one, w = [1] + [0] * 11, [0, 1] + [0] * 10
    wp = one
    for bit in bin(P)[2:]:
        wp = poly_mul(wp, wp)
        if bit == "1":
            wp = poly_mul(wp, w)
    images = [one]
    for _ in range(11):
        images.append(poly_mul(images[-1], wp))

    def frobenius(a):
        return [sum(x * c[i] for x, c in zip(a, images)) % P for i in range(12)]

    rng = Random(0xF12)
    polys = [[0] * 12, one, w, [P-1] * 12] + [[rng.randrange(P) for _ in range(12)] for _ in range(32)]
    for i, a in enumerate(polys):
        b, ap = polys[i-1], frobenius(a)
        x, y, out = as_tower(a), as_tower(b), Tower()
        for op, result in [("f12_mul", poly_mul(a, b)), ("f12_sq", poly_mul(a, a)),
                           ("frobenius", ap), ("frobenius_squared", frobenius(ap))]:
            if op == "f12_mul":
                lib.f12_mul(x, y, out)
            else:
                getattr(lib, op)(x, out)
            for j, (actual, expected) in enumerate(zip(out, as_tower(result))):
                expect(counts, op, (i, j), actual.decode(), expected.decode())


def xmd(msg, dst, aug):
    """RFC 9380 expand_message_xmd with SHA-256, already shortened DST, output length 256."""
    tag = dst + bytes([len(dst)])
    b0 = hashlib.sha256(bytes(64) + aug + msg + b"\x01\x00\x00" + tag).digest()
    prev, out = bytes(32), bytearray()
    for i in range(1, 9):
        block = bytes(x ^ y for x, y in zip(prev, b0))
        prev = hashlib.sha256(block + bytes([i]) + tag).digest()
        out.extend(prev)
    return bytes(out)


def check_expansion(lib, counts):
    rng = Random(0x9380)
    for n, tag, prefix in product([0, 1, 31, 32, 55, 56, 63, 64, 65, 129, 1025],
                                  [0, 1, 43, 254, 255], [0, 64]):
        msg, dst, aug = rng.randbytes(n), rng.randbytes(tag), rng.randbytes(prefix)
        expected = xmd(msg, dst, aug)
        for tail in [b"", b"\xffignored"]:
            result = Wide()
            lib.expand(Slice(msg + tail), n, Slice(dst), Slice(aug), result)
            expect(counts, "expand", (n, tag, prefix, tail), bytes(result), expected)


def flip(data):
    return bytes([data[0] ^ 1]) + data[1:]


def check_signatures(lib, counts, fixture, keys, committee):
    for i, (_, ok) in enumerate(fixture["keys"]):
        expect(counts, "valid_key", i, lib.valid_key(Key.from_buffer_copy(keys[i])), ok)
    for name, ids, msg, sig, ok in fixture["aggregates"]:
        data = b"".join(keys[i] for i in ids)
        digest = Digest.from_buffer_copy(bytes.fromhex(msg))
        signature = Signature.from_buffer_copy(bytes.fromhex(sig))
        result = lib.verify_aggregate(Slice(data), len(data), digest, signature)
        expect(counts, "verify_aggregate", name, result, ok)
        if name.startswith("verify") and len(ids) == 1:
            result = lib.verify(Key.from_buffer_copy(data), Slice(digest), signature,
                                Slice(DST), Slice(b""))
            expect(counts, "verify", name, result, ok)
        if name == "3 signers":
            for tail, used, want in [(b"extra", len(data), True), (b"", 0, False),
                                     (b"", len(data)-1, False), (b"", len(data)+48, False),
                                     (b"", MAX, False)]:
                result = lib.verify_aggregate(Slice(data + tail), used, digest, signature)
                expect(counts, "aggregate_extent", used, result, want)

    key = Key.from_buffer_copy(committee[0])
    for i, row in enumerate(fixture["singles"]):
        msg, dst, aug, raw = map(bytes.fromhex, row)
        signature = Signature.from_buffer_copy(raw)
        ok = lib.verify(key, Slice(msg), signature, Slice(dst), Slice(aug))
        expect(counts, "verify", i, ok, True)
        for suffix, used, domain, prefix, want in [
            (b"ignored", len(msg), dst, aug, True),
            (b"", len(msg) + 1, dst, aug, False),
            (b"+", len(msg) + 1, dst, aug, False),
            (b"", len(msg), flip(dst), aug, False),
            (b"", len(msg), dst, aug + b"+", False),
        ]:
            ok = lib.verify_prefix(key, Slice(msg + suffix), used, signature,
                                   Slice(domain), Slice(prefix))
            expect(counts, "verify_prefix", (i, used, suffix, domain == dst, prefix == aug), ok, want)


def check_groups(lib, counts, groups, committee):
    for i, (rows, raw, sig, valid) in enumerate(groups):
        keys = b"".join(committee[k] for row in rows for k in row)
        lengths = list(map(len, rows))
        digests = bytes.fromhex(raw)
        signature = Signature.from_buffer_copy(bytes.fromhex(sig))

        def run(label, expected, k=keys, nk=len(keys), lens=lengths, n=len(rows),
                d=digests, nd=len(digests), s=signature):
            result = lib.verify_groups(Slice(k), nk, Slice(lens, U64), n, Slice(d), nd, s)
            expect(counts, "verify_groups", (i, label), result, expected)

        run("reference", valid)
        if not valid:
            # Repeated signer. The Rust pairing still accepts this signature.
            result = lib.verify_aggregate(Slice(keys), len(keys),
                                          Digest.from_buffer_copy(digests), signature)
            expect(counts, "aggregate_duplicate", i, result, False)
        elif rows == [[0, 1, 2]]:
            # The signature still verifies if the same digest is processed twice.
            run("repeated digest", False, lens=[2, 1], n=2, d=digests * 2, nd=64)
        elif rows == [[0]]:
            opposite = bytes([committee[1][0] ^ 32]) + committee[1][1:]
            # The second group sums to the identity. Its pairing factor would be one.
            run("identity group", False, k=keys + committee[1] + opposite, nk=144,
                lens=[1, 2], n=2, d=digests + flip(digests), nd=64)
        elif rows == [[0, 1], [2]]:
            run("unused tails", True, k=keys + b"!", lens=lengths + [MAX], d=digests + b"!")
            run("changed digest", False, d=flip(digests))
            run("swapped groups", False, d=digests[32:] + digests[:32])
            run("changed boundaries", False, lens=[1, 2])
            run("empty group", False, lens=[3, 0])
            run("oversized second group", False, lens=[2, MAX])
            run("unused key", False, lens=[1, 1])
            run("too few lengths", False, lens=[2])
            run("empty", False, nk=0, n=0, nd=0)
            run("group count", False, n=1)
            run("short key", False, nk=len(keys)-1)
            run("past keys", False, nk=len(keys)+48)
            run("short digest", False, nd=len(digests)-1)
            run("past digests", False, d=digests[:32])
            run("invalid signature", False, s=Signature())
            run("invalid key", False, k=keys[:96] + bytes(48))


def coordinates(key):
    x = int.from_bytes(key, "big") & ((1 << 381) - 1)
    y = pow(x**3 + 4, (P + 1)//4, P)
    if (2 * y > P) != bool(key[0] & 32):
        y = P - y
    return list(Fp.encode(x * R % P).digits), list(Fp.encode(y * R % P).digits)


def check_roster(lib, counts, groups, committee, spare):
    roster = Roster()
    lib.init_roster(roster)
    expect(counts, "empty_roster", "count", roster.count, 0)
    single = [(rows[0], Digest.from_buffer_copy(bytes.fromhex(raw)),
               Signature.from_buffer_copy(bytes.fromhex(sig)))
              for rows, raw, sig, ok in groups if ok and len(rows) == 1]
    _, first_digest, first_sig = next(entry for entry in single if entry[0] == [0])

    def selected(label, expected, bitmap, used=None, digest=first_digest, sig=first_sig):
        before = bytes(roster)
        if used is None:
            used = len(bitmap)
        result = lib.verify_selected(roster, Slice(bitmap), used, digest, sig)
        expect(counts, "verify_selected", label, result, expected)
        if bytes(roster) != before:
            raise ValueError(f"verify_selected modified roster for {label}")

    def refused(label, key):
        before = bytes(roster)
        expect(counts, "push_refused", label, lib.push_key(roster, Key.from_buffer_copy(key)), False)
        if bytes(roster) != before:
            raise ValueError(f"push_key modified roster on refusal for {label}")

    selected("empty roster", False, b"")
    for i, key in enumerate(committee):
        n = i + 1
        expect(counts, "push_key", i, lib.push_key(roster, Key.from_buffer_copy(key)), True)
        expect(counts, "roster_count", i, roster.count, n)
        section = slice(12*i, 12*n)
        expect(counts, "coordinates", i, (roster.x[section], roster.y[section]), coordinates(key))
        if n in (1, 8, 9, 16, 17, 24, 25):
            used = (n + 7)//8
            bits = (1).to_bytes(used, "little")
            selected(("width", n), True, bits)
            selected(("extra byte", n), False, bits + b"\0")
        if n == 1:
            refused("duplicate", key)
            refused("malformed", bytes(48))
            refused("infinity", b"\xc0" + bytes(47))
            for limb in (roster.x, roster.y):
                limb[0] |= 1 << 32
                selected("out-of-range digit", False, b"\1")
                refused("out-of-range digit", spare)
                limb[0] &= 0xffffffff

    refused("full", spare)
    for seats, digest, sig in single:
        bits = sum(1 << i for i in seats).to_bytes(4, "little")
        selected(("seats", seats), True, bits + b"\xff", 4, digest, sig)
    selected("no seats", False, bytes(4))
    selected("spare bit", False, b"\1\0\0\x80")
    selected("wrong signer", False, b"\2\0\0\0")
    selected("short bitmap", False, b"\1\0\0", 4)
    selected("wrong width", False, b"\1\0\0\0", 3)
    roster.count = 32
    selected("count outside capacity", False, b"\1\0\0\0")


# Keep individual categories stable. A new boundary case in one operation
# must never hide a lost comparison in another.
EXPECTED = {
    "aggregate_duplicate": 1, "aggregate_extent": 5, "coordinates": 31,
    "diff": 7377, "digit": 625, "empty_roster": 1, "expand": 220,
    "f12_mul": 432, "f12_sq": 432, "field_from_wide": 772,
    "frobenius": 432, "frobenius_squared": 432, "ge": 7377, "mul": 7377,
    "plus": 7377, "push_key": 31, "push_refused": 6, "roster_count": 31,
    "sub": 7377, "valid_key": 205, "verify": 38, "verify_aggregate": 83,
    "verify_groups": 28, "verify_prefix": 45, "verify_selected": 27,
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--library-json", type=Path, required=True)
    parser.add_argument("--core", type=Path, required=True)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    raw = (HERE / "fixtures.json").read_bytes()
    if hashlib.sha256(raw).hexdigest() != FIXTURE_SHA256:
        raise ValueError("fixture digest mismatch")
    fixture = json.loads(raw)
    keys = [bytes.fromhex(key) for key, _ in fixture["keys"]]
    committee = [keys[i] for i in fixture["committee"]]
    spare = next(k for k, (_, ok) in zip(keys, fixture["keys"]) if ok and k not in committee)
    counts = Counter()
    with tempfile.TemporaryDirectory(prefix="blst-check-") as tmp:
        lib = compile_library(Path(tmp), json.loads(args.library_json.read_bytes()),
                              json.loads(args.core.read_bytes()), args.cc)
        bind(lib)
        check_arithmetic(lib, counts)
        check_extension(lib, counts)
        check_expansion(lib, counts)
        check_signatures(lib, counts, fixture, keys, committee)
        check_groups(lib, counts, fixture["groups"], committee)
        check_roster(lib, counts, fixture["groups"], committee, spare)
    if dict(counts) != EXPECTED:
        raise ValueError(f"Unexpected BLS comparison inventory {counts}")
    print(json.dumps(dict(counts, total=sum(counts.values())), sort_keys=True))


if __name__ == "__main__":
    main()
