#!/opt/homebrew/bin/python3.12
"""Public-key validation and key-dependent verification edge cases for libraries/p256.

Keys: valid uncompressed and compressed (both parities), off-curve points (y + 1,
twist-like x with a fabricated y), x or y = p, x or y >= p, compressed x with no square
root, compressed x = p, the identity encoding 00, the hybrid tags 06/07, wrong lengths,
the points of small order that do not exist on P-256 (cofactor 1, so (x, 0) is never on
the curve), and x = 0 (on the curve: y^2 = b). For each key the driver's
`public_key_valid` (A) is compared with the model, and for valid keys a correct
signature must verify (V) while for invalid keys a signature made with the matching
private key of a nearby valid point must not.

`public_key_from_coordinates` (J) is checked against the same model on (x, y) pairs.

Usage: p256_keys.py --driver review_p256_probe
"""
import argparse
import random
import subprocess
import sys

import ec_ref as E


def sqrt_p(v):
    r = pow(v, (E.p + 1) // 4, E.p)
    return r if r * r % E.p == v % E.p else None


def comp(P):
    return bytes([2 + (P[1] & 1)]) + E.i2b(P[0])


def model_valid(key):
    if len(key) == 65 and key[0] == 4:
        x, y = E.b2i(key[1:33]), E.b2i(key[33:])
        return x < E.p and y < E.p and E.on_curve((x, y))
    if len(key) == 33 and key[0] in (2, 3):
        x = E.b2i(key[1:])
        if x >= E.p:
            return False
        y = sqrt_p((x ** 3 + E.a * x + E.b) % E.p)
        return y is not None
    return False


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--driver", required=True)
    args = ap.parse_args()
    rng = random.Random(99)
    keys = []
    for _ in range(6):
        d = rng.randrange(1, E.n)
        P = E.mul(d, E.G)
        keys += [("valid-uncompressed", E.enc_point(P)), ("valid-compressed", comp(P)),
                 ("off-curve y+1", b"\x04" + E.i2b(P[0]) + E.i2b((P[1] + 1) % E.p)),
                 ("y+p", b"\x04" + E.i2b(P[0]) + E.i2b(P[1] + E.p) if P[1] + E.p < 2**256 else E.enc_point(P)),
                 ("hybrid06/07", bytes([6 + (P[1] & 1)]) + E.enc_point(P)[1:]),
                 ("wrong-parity", bytes([3 - (P[1] & 1)]) + E.i2b(P[0])),
                 ("truncated", E.enc_point(P)[:64]), ("long", E.enc_point(P) + b"\x00")]
    # x with no square root
    x = 1
    while sqrt_p((x ** 3 + E.a * x + E.b) % E.p) is not None:
        x += 1
    keys += [("no-sqrt-compressed", b"\x02" + E.i2b(x)), ("no-sqrt-03", b"\x03" + E.i2b(x))]
    y0 = sqrt_p(E.b)
    keys += [("x=0 on curve", b"\x04" + bytes(32) + E.i2b(y0)), ("x=0 compressed", b"\x02" + bytes(32)),
             ("x=p compressed", b"\x02" + E.i2b(E.p)), ("x=p+0 uncompressed", b"\x04" + E.i2b(E.p) + E.i2b(y0)),
             ("(x,0)", b"\x04" + E.i2b(x) + bytes(32)), ("zeros", b"\x04" + bytes(64)),
             ("identity 00", b"\x00"), ("empty", b""), ("G", E.enc_point(E.G)),
             ("-G", E.enc_point((E.G[0], E.p - E.G[1]))), ("x=2^256-1", b"\x02" + b"\xff" * 32)]
    lines, meta = [], []
    for name, key in keys:
        lines.append(f"A {key.hex() if key else '-'}")
        meta.append(("A", name, key, model_valid(key)))
        # signature check: sign with a fresh key for a valid point, use its sig with this key
        d = rng.randrange(1, E.n)
        dg = rng.randbytes(32)
        k = rng.randrange(1, E.n)
        r, s = E.sign_with_k(d, dg, k)
        want = model_valid(key) and key == E.enc_point(E.mul(d, E.G))
        lines.append(f"V {key.hex() if key else '-'} {dg.hex()} {E.i2b(r).hex()} {E.i2b(s).hex()}")
        meta.append(("V-foreign", name, key, False))
    # matching signatures for the valid keys
    for _ in range(6):
        d = rng.randrange(1, E.n)
        P = E.mul(d, E.G)
        dg = rng.randbytes(32)
        r, s = E.sign_with_k(d, dg, rng.randrange(1, E.n))
        for key in (E.enc_point(P), comp(P)):
            lines.append(f"V {key.hex()} {dg.hex()} {E.i2b(r).hex()} {E.i2b(s).hex()}")
            meta.append(("V-own", "valid", key, True))
    # J on coordinates
    for name, key in keys:
        if len(key) == 65 and key[0] in (4, 6, 7):
            lines.append(f"J {key[1:33].hex()} {key[33:].hex()}")
            meta.append(("J", name, key, model_valid(b"\x04" + key[1:])))
    out = subprocess.run([args.driver], input="\n".join(lines) + "\n", capture_output=True,
                         text=True, check=True).stdout.split("\n")
    bad = 0
    for (op, name, key, want), got in zip(meta, out):
        ok = got.split()[0] == "1" if got else None
        if ok != want:
            bad += 1
            print(f"MISMATCH {op} {name}: got {got[:40]!r} want {int(want)}")
    print(f"{len(meta)} key checks, {bad} mismatches")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
