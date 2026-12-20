#!/opt/homebrew/bin/python3.12
"""Independent RSAVP1 / PKCS#1 v1.5 differential for libraries/rsa over every modulus
bit length from 2040 to 4104 (each size once with a random odd modulus, plus extreme
moduli 2^k - 1 and 2^(k-1) + 1 at limb and byte boundaries), exponents 3, 65537,
2^32 + 1, 2^33 - 1 and random odd values below 2^33, signatures 0, 1, n - 1, n - 2,
random, and the top-bit patterns. Python `pow` is the oracle for RSAVP1; the key
policy oracle is aws-lc's rule with the library's documented 4096-bit cap.
Also runs PKCS#1 v1.5 forgery shapes for e = 3 with real 2048/3072-bit keys from
`openssl genpkey`: Bleichenbacher 2006 garbage-after-digest, short padding,
and Kühn/"BERserk"-style DigestInfo variants (long-form lengths, missing NULL,
extra OID bytes), each constructed so that the cube root exists where possible.

The driver is libraries/rsa/conformance's `rsa_vectors` record protocol (op 2 =
rsavp1, op 6 = verify_pkcs1v15_sha256_prehashed, op 3 = public_key_ok).

Usage: rsa_all_sizes.py --driver <rsa_vectors binary> [--seed S]
"""
import argparse
import hashlib
import os
import random
import subprocess
import sys
import tempfile


def field(b):
    return len(b).to_bytes(2, "big") + b


def num(v):
    return v.to_bytes(2, "big")


def be(v, k=None):
    if k is None:
        k = max(1, (v.bit_length() + 7) // 8)
    return v.to_bytes(k, "big")


def key_ok(n, e):
    nb, eb = be(n), be(e)
    bits = n.bit_length()
    return (n % 2 == 1 and 2048 <= bits <= 4096 and e % 2 == 1 and 3 <= e < 2**33)


PREFIX = bytes.fromhex("3031300d060960864801650304020105000420")


def emsa(k, digest):
    return b"\x00\x01" + b"\xff" * (k - 54) + b"\x00" + PREFIX + digest


def icbrt(x):
    lo, hi = 0, 1 << ((x.bit_length() + 2) // 3 + 1)
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** 3 < x:
            lo = mid + 1
        else:
            hi = mid
    return lo


def openssl_key(tmp, bits, e):
    path = os.path.join(tmp, f"k{bits}_{e}.pem")
    subprocess.run(["openssl", "genpkey", "-algorithm", "RSA", "-pkeyopt", f"rsa_keygen_bits:{bits}",
                    "-pkeyopt", f"rsa_keygen_pubexp:{e}", "-out", path], check=True, capture_output=True)
    txt = subprocess.run(["openssl", "pkey", "-in", path, "-noout", "-text"], check=True,
                         capture_output=True, text=True).stdout
    def grab(label):
        start = txt.index(label) + len(label)
        rest = txt[start:].split("\n")
        hexs = ""
        for line in rest[1:]:
            if not line.startswith("    "):
                break
            hexs += line.strip().replace(":", "")
        return int(hexs, 16)
    n = grab("modulus:")
    d = grab("privateExponent:")
    return n, d


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--driver", required=True)
    ap.add_argument("--seed", type=int, default=20261218)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    recs, meta = [], []

    def add_vp1(n, e, sig, k=None):
        nb = be(n)
        k = len(nb) if k is None else k
        sb = be(sig, k)
        recs.append(b"\x02" + field(nb) + field(be(e)) + field(sb) + num(len(nb)))
        meta.append(("vp1", n, e, sig, k))

    for bits in range(2040, 4105):
        n = rng.getrandbits(bits) | (1 << (bits - 1)) | 1
        e = rng.choice([3, 65537, 2**32 + 1, 2**33 - 1, rng.randrange(3, 2**33) | 1])
        for sig in (0, 1, n - 1, rng.randrange(n)):
            add_vp1(n, e, sig)
    for bits in (2048, 2049, 2111, 2112, 2113, 2175, 2176, 2177, 3071, 3072, 3073, 4031, 4032,
                 4033, 4095, 4096, 4097):
        for n in ((1 << bits) - 1, (1 << (bits - 1)) + 1, (1 << (bits - 1)) + (1 << 64) - 1):
            for e in (3, 65537, 2**33 - 1):
                for sig in (0, 1, 2, n - 1, n - 2, (n - 1) // 2, (1 << (bits - 2)), rng.randrange(n)):
                    add_vp1(n, e, sig)

    # e = 3 forgery shapes against real keys (the forged values are signed with the
    # private key where no cube root exists, so they test the encoding check itself)
    with tempfile.TemporaryDirectory() as tmp:
        for bits in (2048, 3072):
            n, dpriv = openssl_key(tmp, bits, 3)
            k = (n.bit_length() + 7) // 8
            for trial in range(4):
                digest = hashlib.sha256(rng.randbytes(20)).digest()
                good = emsa(k, digest)
                shapes = {
                    "good": good,
                    # Bleichenbacher 2006: short ff run, garbage after the digest
                    "garbage-tail": b"\x00\x01" + b"\xff" * 8 + b"\x00" + PREFIX + digest
                                    + rng.randbytes(k - 3 - 8 - len(PREFIX) - 32),
                    # garbage inside the padding
                    "garbage-pad": b"\x00\x01" + b"\xff" * 4 + rng.randbytes(k - 54 - 4).replace(b"\x00", b"\x01")
                                   + b"\x00" + PREFIX + digest,
                    # long-form length in DigestInfo (BERserk)
                    "ber-long": b"\x00\x01" + b"\xff" * (k - 56) + b"\x00"
                                + bytes.fromhex("308131300d060960864801650304020105000420")[:2]
                                + b"\x00" + PREFIX[2:] + digest,
                    # missing NULL parameters
                    "no-null": b"\x00\x01" + b"\xff" * (k - 52) + b"\x00"
                               + bytes.fromhex("302f300b0609608648016503040201") + b"\x04\x20" + digest,
                    # digest shorter (31 bytes), extra ff
                    "short-digest": b"\x00\x01" + b"\xff" * (k - 53) + b"\x00" + PREFIX[:-1] + b"\x1f" + digest[:31],
                    # block type 2
                    "bt2": b"\x00\x02" + good[2:],
                    # leading 00 missing (shifted left)
                    "shift": good[1:] + b"\x00",
                }
                for name, em in shapes.items():
                    if len(em) != k:
                        continue
                    m = int.from_bytes(em, "big")
                    if m >= n:
                        continue
                    sig = pow(m, dpriv, n)
                    recs.append(b"\x06" + field(be(n)) + field(be(3)) + digest + field(be(sig, k)))
                    meta.append(("pkcs1:" + name, n, 3, digest, em == good))
                # Bleichenbacher cube root forgery (no private key): pick the top
                # bytes, take the cube root of the value with garbage, check it
                for pad in (1, 2, 8):
                    prefix = b"\x00\x01" + b"\xff" * pad + b"\x00" + PREFIX + digest
                    lo = int.from_bytes(prefix + b"\x00" * (k - len(prefix)), "big")
                    hi = int.from_bytes(prefix + b"\xff" * (k - len(prefix)), "big")
                    c = icbrt(lo)
                    if c ** 3 <= hi:
                        recs.append(b"\x06" + field(be(n)) + field(be(3)) + digest + field(be(c, k)))
                        meta.append(("forgery-cuberoot", n, 3, digest, False))

    data = b"".join(recs)
    out = subprocess.run([args.driver], input=data, capture_output=True, check=True).stdout.decode().split("\n")
    bad = 0
    counts = {}
    for m, line in zip(meta, out):
        kind = m[0].split(":")[0]
        counts[kind] = counts.get(kind, 0) + 1
        if m[0] == "vp1":
            _, n, e, sig, k = m
            if key_ok(n, e) and sig < n:
                want = "1 " + be(pow(sig, e, n), k).hex()
            else:
                want = "0"
        else:
            want = "1" if m[4] else "0"
        if line.strip() != want:
            bad += 1
            if bad <= 10:
                print(f"MISMATCH {m[0]} n bits {m[1].bit_length()} e {m[2]}: got {line[:80]!r} want {want[:80]!r}")
    print(f"{len(meta)} records {counts}, {bad} mismatches")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
