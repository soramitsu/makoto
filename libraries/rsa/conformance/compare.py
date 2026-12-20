"""Conformance of the Makoto rsa package against OpenSSL and Python integers.

Throwaway keys are generated with the openssl CLI in a scratch directory under
target/ and deleted afterwards (pass --keep to inspect them). Genuine
signatures come from `openssl dgst -sha256 -sign`. Negative cases are built
here: flipped bits, wrong digests, wrong lengths, signatures not below n, PSS
signatures, malformed PKCS #1 blocks signed with the private exponent through
Python's pow, and e = 3 cube-root forgeries of the Bleichenbacher shape. Every
decision is compared with an independent Python verifier, and every genuine
signature (plus a sample of negatives) with `openssl dgst -verify`. RSAVP1 is
compared with Python's pow on random operands.

Run from anywhere:
    python3.12 libraries/rsa/conformance/compare.py --kamotsu <path to kamotsu>
"""
import argparse
import hashlib
import os
import random
import resource
import shutil
import statistics
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
BINARY = HERE / "target/debug/rsa_vectors"
PREFIX = bytes.fromhex("3031300d060960864801650304020105000420")
MIN_BITS, MAX_BITS = 2048, 4096


# ---------------------------------------------------------------- references

def aws_lc_key_ok(n: bytes, e: bytes, lo: int, hi: int) -> bool:
    """aws-lc-rs 1.19 RsaPublicKeyComponents + aws-lc 0.47 public key check
    + RSA_PKCS1_2048_8192_SHA256 size range, with the caller's range applied."""
    if not n or n[0] == 0 or not e or e[0] == 0:
        return False  # public_component_to_bn
    nv, ev = int.from_bytes(n, "big"), int.from_bytes(e, "big")
    if nv.bit_length() > 16384 or nv % 2 == 0:
        return False
    if ev % 2 == 0 or ev.bit_length() < 2 or ev.bit_length() > 33:
        return False
    bits = nv.bit_length()
    return max(2048, lo) <= bits <= min(8192, hi)


def key_ok(n: bytes, e: bytes, lo: int = MIN_BITS, hi: int = MAX_BITS) -> bool:
    """The Makoto policy: aws-lc's rule with moduli capped at 4096 bits."""
    return aws_lc_key_ok(n, e, lo, min(hi, MAX_BITS))


def encode(k: int, digest: bytes) -> bytes:
    return b"\x00\x01" + b"\xff" * (k - 54) + b"\x00" + PREFIX + digest


def ref_verify(n: bytes, e: bytes, digest: bytes, sig: bytes, lo=MIN_BITS, hi=MAX_BITS) -> bool:
    if len(digest) != 32 or not key_ok(n, e, lo, hi):
        return False
    k = len(n)
    if len(sig) != k:
        return False
    nv, s = int.from_bytes(n, "big"), int.from_bytes(sig, "big")
    if s >= nv:
        return False
    m = pow(s, int.from_bytes(e, "big"), nv)
    return m.to_bytes(k, "big") == encode(k, digest)


def ref_rsavp1(n: bytes, e: bytes, sig: bytes, out_len: int):
    if not key_ok(n, e) or len(sig) != len(n) or out_len < len(n):
        return None
    nv, s = int.from_bytes(n, "big"), int.from_bytes(sig, "big")
    if s >= nv:
        return None
    m = pow(s, int.from_bytes(e, "big"), nv).to_bytes(len(n), "big")
    return m + bytes(out_len - len(n))


# ---------------------------------------------------------------- DER

def der_items(data: bytes):
    """Items of one DER SEQUENCE as (tag, value) pairs."""
    def header(buf, i):
        tag = buf[i]
        length = buf[i + 1]
        i += 2
        if length & 0x80:
            count = length & 0x7F
            length = int.from_bytes(buf[i:i + count], "big")
            i += count
        return tag, length, i

    tag, length, i = header(data, 0)
    assert tag == 0x30
    end = i + length
    items = []
    while i < end:
        tag, length, j = header(data, i)
        items.append((tag, data[j:j + length]))
        i = j + length
    return items


def unsigned(value: bytes) -> bytes:
    """A DER INTEGER as a minimal unsigned big-endian magnitude."""
    return value.lstrip(b"\x00") or b"\x00"


# ---------------------------------------------------------------- keys

class Key:
    def __init__(self, workdir: Path, name: str, bits: int, exponent: int):
        self.pem = workdir / f"{name}.pem"
        self.pub = workdir / f"{name}.pub.pem"
        args = ["openssl", "genpkey", "-algorithm", "RSA", "-pkeyopt", f"rsa_keygen_bits:{bits}",
                "-pkeyopt", f"rsa_keygen_pubexp:{exponent}", "-out", str(self.pem)]
        subprocess.run(args, check=True, capture_output=True)
        subprocess.run(["openssl", "pkey", "-in", str(self.pem), "-pubout", "-out", str(self.pub)],
                       check=True, capture_output=True)
        der = subprocess.run(["openssl", "rsa", "-in", str(self.pem), "-outform", "DER", "-traditional"],
                             check=True, capture_output=True).stdout
        items = der_items(der)
        self.n = unsigned(items[1][1])
        self.e = unsigned(items[2][1])
        self.d = int.from_bytes(items[3][1], "big")
        self.nv = int.from_bytes(self.n, "big")
        self.ev = int.from_bytes(self.e, "big")
        self.k = len(self.n)
        self.bits = self.nv.bit_length()
        self.workdir = workdir

    def sign(self, message: bytes, pss: bool = False) -> bytes:
        msg = self.workdir / "msg.bin"
        msg.write_bytes(message)
        args = ["openssl", "dgst", "-sha256", "-sign", str(self.pem)]
        if pss:
            args += ["-sigopt", "rsa_padding_mode:pss", "-sigopt", "rsa_pss_saltlen:32"]
        return subprocess.run(args + [str(msg)], check=True, capture_output=True).stdout

    def openssl_verifies(self, message: bytes, sig: bytes) -> bool:
        msg = self.workdir / "msg.bin"
        sigf = self.workdir / "sig.bin"
        msg.write_bytes(message)
        sigf.write_bytes(sig)
        r = subprocess.run(["openssl", "dgst", "-sha256", "-verify", str(self.pub), "-signature",
                            str(sigf), str(msg)], capture_output=True)
        return r.returncode == 0 and b"Verified OK" in r.stdout

    def raw_sign(self, block: bytes) -> bytes:
        """Sign an arbitrary k-byte block with the private exponent."""
        return pow(int.from_bytes(block, "big"), self.d, self.nv).to_bytes(self.k, "big")


# ---------------------------------------------------------------- records

def field(b: bytes) -> bytes:
    assert len(b) < 65536
    return len(b).to_bytes(2, "big") + b


def num(v: int) -> bytes:
    return v.to_bytes(2, "big")


def rec_verify_bits(n, e, digest, sig, lo, hi):
    return b"\x01" + field(n) + field(e) + digest + field(sig) + num(lo) + num(hi)


def rec_rsavp1(n, e, sig, out_len):
    return b"\x02" + field(n) + field(e) + field(sig) + num(out_len)


def rec_key(n, e, lo, hi):
    return b"\x03" + field(n) + field(e) + num(lo) + num(hi)


def rec_message(n, e, message, sig):
    return b"\x04" + field(n) + field(e) + field(message) + field(sig)


def rec_repeat(n, e, digest, sig, count):
    return b"\x05" + field(n) + field(e) + digest + field(sig) + num(count)


def rec_verify(n, e, digest, sig):
    return b"\x06" + field(n) + field(e) + digest + field(sig)


# ---------------------------------------------------------------- corpus

def icbrt(v: int) -> int:
    """Floor of the integer cube root."""
    lo, hi = 0, 1 << ((v.bit_length() + 2) // 3 + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** 3 <= v:
            lo = mid
        else:
            hi = mid - 1
    return lo


def flip(b: bytes, bit: int) -> bytes:
    a = bytearray(b)
    a[bit // 8] ^= 1 << (bit % 8)
    return bytes(a)


class Corpus:
    def __init__(self):
        self.records = []  # (label, record bytes, expected line)
        self.counts = {}

    def add(self, label, record, expected):
        self.records.append((label, record, expected))
        kind = label.split(":")[0]
        self.counts[kind] = self.counts.get(kind, 0) + 1

    def verify(self, label, n, e, digest, sig, expect, lo=None, hi=None):
        if lo is None:
            got = ref_verify(n, e, digest, sig)
            self.add(label, rec_verify(n, e, digest, sig), b"1" if got else b"0")
        else:
            got = ref_verify(n, e, digest, sig, lo, hi)
            self.add(label, rec_verify_bits(n, e, digest, sig, lo, hi), b"1" if got else b"0")
        if got != expect:
            raise AssertionError(f"Python reference disagrees with the intended outcome: {label}")

    def message(self, label, n, e, message, sig, expect):
        got = ref_verify(n, e, hashlib.sha256(message).digest(), sig)
        self.add(label, rec_message(n, e, message, sig), b"1" if got else b"0")
        if got != expect:
            raise AssertionError(f"Python reference disagrees with the intended outcome: {label}")


def signature_cases(corpus: Corpus, key: Key, rng: random.Random, messages: int, openssl_checks: list):
    n, e, k = key.n, key.e, key.k
    tag = f"{key.bits}/e={key.ev}"
    for i in range(messages):
        message = rng.randbytes(rng.randrange(0, 200))
        digest = hashlib.sha256(message).digest()
        sig = key.sign(message)
        assert len(sig) == k
        openssl_checks.append((key, message, sig, True))
        corpus.verify(f"genuine:{tag}:{i}", n, e, digest, sig, True)
        corpus.message(f"message:{tag}:{i}", n, e, message, sig, True)
        corpus.message(f"message-altered:{tag}:{i}", n, e, message + b"\x00", sig, False)
        if message:
            corpus.message(f"message-flipped:{tag}:{i}", n, e, flip(message, 0), sig, False)
        corpus.verify(f"genuine-bits:{tag}:{i}", n, e, digest, sig, True, key.bits, key.bits)
        # Flipped signature bits, including the top and bottom bits.
        for bit in [0, 8 * k - 1, rng.randrange(8 * k), rng.randrange(8 * k)]:
            bad = flip(sig, bit)
            corpus.verify(f"flipped-sig:{tag}:{i}:{bit}", n, e, digest, bad, False)
            if bit == 0:
                openssl_checks.append((key, message, bad, False))
        # A different digest.
        for bit in [0, 255, rng.randrange(256)]:
            corpus.verify(f"wrong-digest:{tag}:{i}:{bit}", n, e, flip(digest, bit), sig, False)
        # Wrong lengths.
        corpus.verify(f"length-short:{tag}:{i}", n, e, digest, sig[1:], False)
        corpus.verify(f"length-long:{tag}:{i}", n, e, digest, b"\x00" + sig, False)
        corpus.verify(f"length-long-tail:{tag}:{i}", n, e, digest, sig + b"\x00", False)
        corpus.verify(f"length-empty:{tag}:{i}", n, e, digest, b"", False)
        # A caller policy that excludes this size.
        corpus.verify(f"policy-min:{tag}:{i}", n, e, digest, sig, False, key.bits + 1, 4096)
        corpus.verify(f"policy-max:{tag}:{i}", n, e, digest, sig, False, 2048, key.bits - 1)
        # PSS signatures under PKCS #1 v1.5 verification.
        pss = key.sign(message, pss=True)
        corpus.verify(f"pss:{tag}:{i}", n, e, digest, pss, False)
        if i == 0:
            openssl_checks.append((key, message, pss, False))
    digest = hashlib.sha256(b"fixed message").digest()
    # Signatures not below the modulus, and small values.
    for name, value in [("n", key.nv), ("n+1", key.nv + 1), ("max", 256 ** k - 1),
                        ("n+good", key.nv + int.from_bytes(key.raw_sign(encode(k, digest)), "big"))]:
        if value < 256 ** k:
            corpus.verify(f"sig-ge-n:{tag}:{name}", n, e, digest, value.to_bytes(k, "big"), False)
    for value in [0, 1, 2, key.nv - 1]:
        corpus.verify(f"sig-small:{tag}:{value % 1000}", n, e, digest, value.to_bytes(k, "big"), False)
    # The exact encoding signed with d verifies; every malformed block does not.
    good = encode(k, digest)
    corpus.verify(f"raw-good:{tag}", n, e, digest, key.raw_sign(good), True)
    ps = k - 54
    garbage = rng.randbytes(40)
    malformed = {
        "short-padding-garbage": b"\x00\x01" + b"\xff" * 8 + b"\x00" + PREFIX + digest
        + rng.randbytes(k - 11 - 51),
        "garbage-after-digest": b"\x00\x01" + b"\xff" * (ps - 40) + b"\x00" + PREFIX + digest + garbage,
        "zero-after-digest": b"\x00\x01" + b"\xff" * (ps - 1) + b"\x00" + PREFIX + digest + b"\x00",
        "padding-7-ff": b"\x00\x01" + b"\xff" * 7 + b"\x00" + PREFIX + digest + bytes(k - 10 - 51),
        "type-2": b"\x00\x02" + b"\xff" * ps + b"\x00" + PREFIX + digest,
        "type-0": b"\x00\x00" + b"\xff" * ps + b"\x00" + PREFIX + digest,
        "no-separator": b"\x00\x01" + b"\xff" * (ps + 1) + PREFIX + digest,
        "separator-early": b"\x00\x01" + b"\xff" * (ps - 1) + b"\x00\x00" + PREFIX + digest,
        "ps-with-fe": b"\x00\x01" + b"\xff" * 5 + b"\xfe" + b"\xff" * (ps - 6) + b"\x00" + PREFIX + digest,
        "ps-zeros": b"\x00\x01" + b"\x00" * ps + b"\x00" + PREFIX + digest,
        "no-null-params": b"\x00\x01" + b"\xff" * (ps + 2) + b"\x00"
        + bytes.fromhex("302f300b0609608648016503040201") + b"\x04\x20" + digest,
        "sha384-oid": b"\x00\x01" + b"\xff" * ps + b"\x00"
        + bytes.fromhex("3031300d060960864801650304020205000420") + digest,
        "sha1-prefix": b"\x00\x01" + b"\xff" * (ps + 16) + b"\x00"
        + bytes.fromhex("3021300906052b0e03021a05000414") + digest[:20],
        "length-byte-off": b"\x00\x01" + b"\xff" * ps + b"\x00" + PREFIX[:-1] + b"\x21" + digest,
        "digest-shifted": b"\x00\x01" + b"\xff" * (ps - 1) + b"\x00" + PREFIX + digest + b"\xff",
        "truncated-digest": b"\x00\x01" + b"\xff" * (ps + 1) + b"\x00" + PREFIX + digest[:31],
        "leading-01": b"\x01\x01" + b"\xff" * ps + b"\x00" + PREFIX + digest,
    }
    for name, block in malformed.items():
        assert len(block) == k, name
        if int.from_bytes(block, "big") >= key.nv:
            continue
        corpus.verify(f"malformed:{tag}:{name}", n, e, digest, key.raw_sign(block), False)
    # Bleichenbacher's e = 3 forgery: a cube root whose cube starts with a
    # short-padded prefix and ends in garbage. Lax parsers accept it.
    if key.ev == 3:
        for pad in [1, 2, 8]:
            prefix = b"\x00\x01" + b"\xff" * pad + b"\x00" + PREFIX + digest
            g = k - len(prefix)
            low = int.from_bytes(prefix, "big") << (8 * g)
            s = icbrt(low + (1 << (8 * g)) - 1)
            cube = (s ** 3).to_bytes(k, "big") if s ** 3 < 256 ** k else b""
            if not cube.startswith(prefix) or s >= key.nv:
                raise AssertionError(f"cube-root forgery construction failed for pad {pad}")
            forged = s.to_bytes(k, "big")
            corpus.verify(f"forgery-e3:{tag}:pad{pad}", n, e, digest, forged, False)
            if pad == 8:
                openssl_checks.append((key, b"fixed message", forged, False))


def policy_cases(corpus: Corpus, keys, rng: random.Random):
    def check(label, n, e, lo=MIN_BITS, hi=MAX_BITS):
        want = key_ok(n, e, lo, hi)
        corpus.add(f"policy:{label}", rec_key(n, e, lo, hi), b"1" if want else b"0")
        return want

    base = keys[0]
    for key in keys:
        check(f"genuine-{key.bits}-{key.ev}", key.n, key.e)
        check(f"exact-{key.bits}", key.n, key.e, key.bits, key.bits)
        check(f"above-{key.bits}", key.n, key.e, key.bits + 1, 8192)
        check(f"below-{key.bits}", key.n, key.e, 0, key.bits - 1)
    n = base.n
    exponents = {
        "e-empty": b"", "e-0": b"\x00", "e-1": b"\x01", "e-2": b"\x02", "e-3": b"\x03", "e-4": b"\x04",
        "e-5": b"\x05", "e-255": b"\xff", "e-256": b"\x01\x00", "e-257": b"\x01\x01",
        "e-65537": b"\x01\x00\x01", "e-65537-lead0": b"\x00\x01\x00\x01",
        "e-2^32+1": b"\x01\x00\x00\x00\x01", "e-2^33-1": b"\x01\xff\xff\xff\xff",
        "e-2^33+1": b"\x02\x00\x00\x00\x01", "e-2^40-1": b"\xff\xff\xff\xff\xff",
        "e-6-bytes": b"\x01\x00\x00\x00\x00\x01", "e-even-4": b"\x01\x00\x00\x02",
        "e-2^32-1": b"\xff\xff\xff\xff",
    }
    for name, e in exponents.items():
        check(name, n, e)
    moduli = {
        "n-empty": b"",
        "n-lead0": b"\x00" + n,
        "n-even": (base.nv - 1).to_bytes(base.k, "big"),
        "n-2047-bits": ((1 << 2046) | 1 | rng.getrandbits(2046)).to_bytes(256, "big"),
        "n-2048-bits": ((1 << 2047) | 1 | rng.getrandbits(2047)).to_bytes(256, "big"),
        "n-2049-bits": ((1 << 2048) | 1 | rng.getrandbits(2048)).to_bytes(257, "big"),
        "n-4095-bits": ((1 << 4094) | 1 | rng.getrandbits(4094)).to_bytes(512, "big"),
        "n-4096-bits": ((1 << 4095) | 1 | rng.getrandbits(4095)).to_bytes(512, "big"),
        "n-4097-bits": ((1 << 4096) | 1 | rng.getrandbits(4096)).to_bytes(513, "big"),
        "n-8192-bits": ((1 << 8191) | 1 | rng.getrandbits(8191)).to_bytes(1024, "big"),
        "n-1-byte": b"\x03",
    }
    for name, value in moduli.items():
        check(name, value, b"\x01\x00\x01")
    for lo, hi in [(0, 0), (0, 65535), (2048, 2048), (2049, 4096), (4096, 4096), (3000, 2000)]:
        check(f"range-{lo}-{hi}", n, base.e, lo, hi)


def rsavp1_cases(corpus: Corpus, rng: random.Random, count: int):
    def case(label, nv, ev, s, out_extra=0):
        k = (nv.bit_length() + 7) // 8
        n = nv.to_bytes(k, "big")
        e = ev.to_bytes((ev.bit_length() + 7) // 8, "big")
        sig = s.to_bytes(k, "big") if s < 256 ** k else s.to_bytes(k + 1, "big")
        want = ref_rsavp1(n, e, sig, k + out_extra)
        line = b"0" if want is None else b"1 " + want.hex().encode()
        corpus.add(f"rsavp1:{label}", rec_rsavp1(n, e, sig, k + out_extra), line)

    def random_modulus(bits):
        return (1 << (bits - 1)) | rng.getrandbits(bits - 1) | 1

    for i in range(count):
        bits = rng.randrange(2048, 4097)
        nv = random_modulus(bits)
        ev = rng.choice([3, 17, 65537, rng.randrange(3, 1 << 33) | 1, rng.randrange(1 << 32, 1 << 33) | 1])
        case(f"random:{i}:{bits}", nv, ev, rng.randrange(nv))
    # Sizes at limb boundaries and extreme moduli.
    for bits in [2048, 2049, 2111, 2112, 2113, 2175, 2176, 3071, 3072, 3073, 4031, 4032, 4033, 4095, 4096]:
        for nv in [random_modulus(bits), (1 << bits) - 1, (1 << (bits - 1)) + 1,
                   (1 << (bits - 1)) | (rng.getrandbits(64) | 1)]:
            for ev in [3, 65537, (1 << 33) - 1]:
                for s in [0, 1, 2, nv - 1, nv - 2, rng.randrange(nv)]:
                    case(f"edge:{bits}:{nv % 997}:{ev}:{s % 1000}", nv, ev, s)
    # Output windows: longer windows keep their tail, shorter ones are refused.
    nv = random_modulus(2048)
    case("window-long", nv, 65537, rng.randrange(nv), 7)
    case("window-short", nv, 65537, rng.randrange(nv), -1)
    case("sig-equals-n", nv, 65537, nv)
    case("sig-too-wide", nv, 65537, nv + (1 << 2048))


# ---------------------------------------------------------------- driver

def run(binary: Path, stdin: bytes) -> list:
    r = subprocess.run([binary], input=stdin, capture_output=True, env={"PATH": ""})
    if r.returncode != 0:
        raise RuntimeError(f"driver exited with {r.returncode}: {r.stderr[-400:]!r}")
    return r.stdout.splitlines()


def child_cpu(binary: Path, stdin: bytes):
    """Output lines and user + system CPU seconds of one driver run."""
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    lines = run(binary, stdin)
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    used = (after.ru_utime - before.ru_utime) + (after.ru_stime - before.ru_stime)
    return lines, used


def time_verify(binary: Path, key: Key, trials: int, count: int):
    """Median CPU time of one default verification: the difference between a
    run of `count` verifications and an idle run, divided by `count`. CPU time
    rather than wall time, because the machine is shared."""
    message = b"timing message"
    digest = hashlib.sha256(message).digest()
    sig = key.sign(message)
    idle = rec_repeat(key.n, key.e, digest, sig, 0)
    busy = rec_repeat(key.n, key.e, digest, sig, count)
    per = []
    for _ in range(trials):
        out0, t0 = child_cpu(binary, idle)
        out1, t1 = child_cpu(binary, busy)
        assert out0 == [b"0"] and out1 == [str(count).encode()]
        per.append((t1 - t0) / count)
    return statistics.median(per), min(per), max(per)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--kamotsu", type=Path, required=True)
    parser.add_argument("--seed", type=int, default=20261218)
    parser.add_argument("--messages", type=int, default=3)
    parser.add_argument("--random", type=int, default=300)
    parser.add_argument("--timing-trials", type=int, default=31)
    parser.add_argument("--timing-count", type=int, default=2000)
    parser.add_argument("--keep", action="store_true")
    parser.add_argument("--skip-build", action="store_true")
    args = parser.parse_args()
    rng = random.Random(args.seed)
    if not args.skip_build:
        subprocess.run([args.kamotsu.resolve(), "--package", str(HERE), "build"], check=True)
    workdir = HERE / "target/keys"
    if workdir.exists():
        shutil.rmtree(workdir)
    workdir.mkdir(parents=True)
    try:
        specs = [("k2048", 2048, 65537), ("k2050", 2050, 65537), ("k2056", 2056, 65537),
                 ("k2110", 2110, 65537), ("k3000", 3000, 65537), ("k3072", 3072, 65537),
                 ("k4090", 4090, 65537), ("k4096", 4096, 65537), ("e3-2048", 2048, 3),
                 ("e3-3072", 3072, 3), ("e33-2048", 2048, 4294967297), ("e17-2056", 2056, 17)]
        keys = [Key(workdir, name, bits, exp) for name, bits, exp in specs]
        outside = [Key(workdir, "k2047", 2047, 65537), Key(workdir, "k4104", 4104, 65537)]
        corpus = Corpus()
        openssl_checks = []
        for key in keys:
            signature_cases(corpus, key, rng, args.messages, openssl_checks)
        for key in outside:
            message = b"outside the size range"
            sig = key.sign(message)
            openssl_checks.append((key, message, sig, True))
            corpus.verify(f"outside-range:{key.bits}", key.n, key.e, hashlib.sha256(message).digest(),
                          sig, False)
        policy_cases(corpus, keys + outside, rng)
        rsavp1_cases(corpus, rng, args.random)

        # OpenSSL agrees with the intended outcome of every sampled signature.
        for key, message, sig, want in openssl_checks:
            if key.openssl_verifies(message, sig) != want:
                raise AssertionError(f"openssl disagrees on a {key.bits}-bit case (expected {want})")

        stdin = b"".join(r for _, r, _ in corpus.records)
        got = run(BINARY, stdin)
        expected = [x for _, _, x in corpus.records]
        if len(got) != len(expected):
            raise AssertionError(f"driver printed {len(got)} lines for {len(expected)} records")
        bad = [corpus.records[i][0] for i, (a, b) in enumerate(zip(got, expected)) if a != b]
        if bad:
            raise AssertionError(f"{len(bad)} mismatches, first: {bad[:5]}")
        accepted = sum(1 for x in expected if x == b"1")
        print(f"All {len(expected)} records matched the Python reference "
              f"({accepted} accepted signatures or keys, RSAVP1 blocks compared exactly).")
        print("Cases by kind: " + ", ".join(f"{k} {v}" for k, v in sorted(corpus.counts.items())))
        print(f"OpenSSL cross-checked {len(openssl_checks)} signatures "
              f"({sum(1 for c in openssl_checks if c[3])} valid).")
        if args.timing_trials > 0:
            for key, count in [(keys[0], args.timing_count), (keys[5], args.timing_count // 2),
                               (keys[7], args.timing_count // 4)]:
                med, lo, hi = time_verify(BINARY, key, args.timing_trials, count)
                print(f"{key.bits}-bit prehashed verify (e = {key.ev}), checked native build: "
                      f"median {med * 1e6:.1f} us CPU over {args.timing_trials} runs of {count} "
                      f"(min {lo * 1e6:.1f}, max {hi * 1e6:.1f})")
    finally:
        if not args.keep:
            shutil.rmtree(workdir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
