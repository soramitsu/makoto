#!/usr/bin/env python3.12
"""Differential conformance for libraries/p256.

References: the openssl CLI (keys generated locally, signatures produced and checked
by OpenSSL), p256_ref.py (Python big integers, hashlib and hmac; its RFC 6979 nonce is a
transcription of rfc6979 0.4.0 as p256 0.13.2 calls it) and the p256 0.13.2 crate's own
known answers (crate_vectors.py). The Makoto side is
the conformance driver in this directory (src/main.mkt), built with

    kamotsu --package libraries/p256/conformance build

and passed with --driver. Every case prints nothing when it agrees; a summary of counts
per category follows, and the exit status is nonzero on any disagreement.
"""

import argparse
import base64
import hashlib
import os
import random
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import p256_ref as ref  # noqa: E402
import crate_vectors as cv  # noqa: E402

N, P = ref.N, ref.P
SPKI_U = bytes.fromhex("3059301306072a8648ce3d020106082a8648ce3d030107034200")
SPKI_C = bytes.fromhex("3039301306072a8648ce3d020106082a8648ce3d030107032200")
EC_KEY_HEAD = bytes.fromhex("30310201010420")
EC_KEY_TAIL = bytes.fromhex("a00a06082a8648ce3d030107")


def b32(v):
    return v.to_bytes(32, "big")


def hx(b):
    return b.hex() if len(b) else "-"


class OpenSSL:
    def __init__(self, workdir):
        self.dir = workdir
        self.count = 0
        self.calls = 0

    def _path(self, stem):
        self.count += 1
        return os.path.join(self.dir, "%s%d" % (stem, self.count))

    def _write(self, stem, data, mode="wb"):
        path = self._path(stem)
        with open(path, mode) as f:
            f.write(data)
        return path

    def _run(self, args):
        self.calls += 1
        return subprocess.run(["openssl"] + args, capture_output=True)

    def key_pem(self, d):
        der = EC_KEY_HEAD + b32(d) + EC_KEY_TAIL
        text = "-----BEGIN EC PRIVATE KEY-----\n%s\n-----END EC PRIVATE KEY-----\n" % (
            base64.b64encode(der).decode()
        )
        return self._write("key", text, "w")

    def pub_pem(self, pub):
        der = (SPKI_U if len(pub) == 65 else SPKI_C) + pub
        text = "-----BEGIN PUBLIC KEY-----\n%s\n-----END PUBLIC KEY-----\n" % (
            base64.b64encode(der).decode()
        )
        return self._write("pub", text, "w")

    def genkey(self):
        pem = self._path("gen")
        out = self._run(["genpkey", "-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:P-256", "-out", pem])
        assert out.returncode == 0, out.stderr
        der = self._run(["ec", "-in", pem, "-outform", "DER"]).stdout
        # SEC1 ECPrivateKey: 30 77 02 01 01 04 20 <d> a0 0a <oid> a1 44 03 42 00 <pub>
        assert der[:7] == bytes.fromhex("30770201010420"), der[:8].hex()
        return int.from_bytes(der[7:39], "big"), der[-65:]

    def sign_digest(self, d, digest):
        sig = self._path("sig")
        out = self._run(["pkeyutl", "-sign", "-inkey", self.key_pem(d), "-in", self._write("dg", digest), "-out", sig])
        assert out.returncode == 0, out.stderr
        return open(sig, "rb").read()

    def verify_digest(self, pub, digest, der):
        out = self._run(
            ["pkeyutl", "-verify", "-pubin", "-inkey", self.pub_pem(pub), "-in", self._write("dg", digest),
             "-sigfile", self._write("sig", der)]
        )
        return out.returncode == 0

    def sign_msg(self, d, msg):
        sig = self._path("sig")
        out = self._run(["dgst", "-sha256", "-sign", self.key_pem(d), "-out", sig, self._write("msg", msg)])
        assert out.returncode == 0, out.stderr
        return open(sig, "rb").read()

    def verify_msg(self, pub, msg, der):
        out = self._run(
            ["dgst", "-sha256", "-verify", self.pub_pem(pub), "-signature", self._write("sig", der),
             self._write("msg", msg)]
        )
        return out.returncode == 0


class Corpus:
    def __init__(self):
        self.cases = []  # (category, command, expected)
        self.notes = {}

    def add(self, category, command, expected):
        self.cases.append((category, command, expected))


def neg_point(pt):
    return (pt[0], (P - pt[1]) % P)


def forge_with_x(x, rng):
    """A valid (Q, digest, r, s) whose verification point R has x-coordinate x."""
    y = ref.sqrt_mod_p((x * x * x + ref.A * x + ref.B) % P)
    if y is None:
        return None
    big_r = (x, y)
    r = x % N
    if r == 0:
        return None
    while True:
        s = rng.randrange(1, N)
        z = rng.randrange(0, N)
        w = ref.inv(s, N)
        u1, u2 = z * w % N, r * w % N
        if u2 == 0:
            continue
        rest = ref.affine_add(big_r, neg_point(ref.scalar_mult(u1, ref.G)) if u1 else None)
        if rest is None:
            continue
        q = ref.scalar_mult(ref.inv(u2, N), rest)
        if q is None:
            continue
        return q, b32(z), r, s


def build(rng, ossl, n_keys, n_msgs, n_scalars):
    c = Corpus()

    # ---- keys generated by openssl -------------------------------------------------
    keys = [ossl.genkey() for _ in range(n_keys)]
    for d, pub in keys:
        pt = ref.sec1_decode(pub)
        assert pt is not None and ref.scalar_mult(d, ref.G) == pt
        c.add("keys/openssl-derive", "P " + hx(b32(d)), "1 " + pub.hex())
        c.add("keys/valid", "A " + hx(pub), "1")
        c.add("keys/valid", "A " + hx(ref.sec1_compressed(pt)), "1")
        c.add("keys/convert", "C " + hx(pub), "1 " + ref.sec1_compressed(pt).hex())
        c.add("keys/convert", "U " + hx(ref.sec1_compressed(pt)), "1 " + pub.hex())
        c.add("keys/convert", "U " + hx(pub), "1 " + pub.hex())
        c.add("keys/jwk", "J %s %s" % (hx(pub[1:33]), hx(pub[33:])), "1 " + pub.hex())
        c.add("keys/secret-valid", "Q " + hx(b32(d)), "1")

    # ---- scalar multiplication against Python big integers -------------------------
    edge = [1, 2, 3, 4, 15, 16, 17, 255, 256, N - 1, N - 2, N - 3, N // 2, N // 2 + 1, 2**128, 2**255,
            2**252 + 1, (2**256 - 1) % N, 0x10101010 << 200, int("f" * 63, 16), int("8" + "0" * 63, 16) % N]
    scal = edge + [rng.randrange(1, N) for _ in range(n_scalars)]
    for k in scal:
        pt = ref.scalar_mult(k, ref.G)
        c.add("scalar/derive", "P " + hx(b32(k)), "1 " + ref.sec1_uncompressed(pt).hex())
    for bad in [0, N, N + 1, 2**256 - 1, P]:
        c.add("scalar/derive-invalid", "P " + hx(b32(bad)), "0")
        c.add("keys/secret-valid", "Q " + hx(b32(bad)), "0")

    # ---- openssl signs, Makoto verifies --------------------------------------------
    sigs = []  # (pub, digest, r, s, msg)
    for d, pub in keys:
        for _ in range(n_msgs):
            msg = bytes(rng.randrange(256) for _ in range(rng.randrange(0, 300)))
            der = ossl.sign_msg(d, msg)
            parsed = ref.der_parse(der)
            assert parsed is not None, der.hex()
            r, s = parsed
            digest = hashlib.sha256(msg).digest()
            assert ref.verify(pub, digest, r, s)
            sigs.append((pub, digest, r, s, msg))
            c.add("ossl-sign/der-prehashed", "D %s %s %s" % (hx(pub), hx(digest), hx(der)), "1")
            c.add("ossl-sign/message", "M %s %s %s %s" % (hx(pub), hx(msg), hx(b32(r)), hx(b32(s))), "1")
            c.add("ossl-sign/raw", "W %s %s %s" % (hx(pub), hx(digest), hx(b32(r) + b32(s))), "1")
            c.add("der/parse-openssl", "E " + hx(der), "1 " + (b32(r) + b32(s)).hex())
            c.add("der/encode", "F " + hx(b32(r) + b32(s)), "1 " + der.hex())
            low = s <= N // 2
            c.add("ossl-sign/low-s", "L %s %s %s %s" % (hx(pub), hx(digest), hx(b32(r)), hx(b32(s))),
                  "1" if low else "0")
            # the other S is equally valid without the low-S rule
            s2 = N - s
            c.add("ossl-sign/other-s", "V %s %s %s %s" % (hx(pub), hx(digest), hx(b32(r)), hx(b32(s2))), "1")
            c.add("ossl-sign/low-s", "L %s %s %s %s" % (hx(pub), hx(digest), hx(b32(r)), hx(b32(s2))),
                  "0" if low else "1")
            # compressed key form
            cpub = ref.sec1_compressed(ref.sec1_decode(pub))
            c.add("ossl-sign/compressed-key", "V %s %s %s %s" % (hx(cpub), hx(digest), hx(b32(r)), hx(b32(s))), "1")
        # raw digests through pkeyutl, including digests at and above n
        for digest in [bytes(32), b32(N), b32(N + 5), b"\xff" * 32, b32(1)] + [os.urandom(32) for _ in range(2)]:
            der = ossl.sign_digest(d, digest)
            r, s = ref.der_parse(der)
            assert ref.verify(pub, digest, r, s), digest.hex()
            c.add("ossl-sign/digest-edge", "D %s %s %s" % (hx(pub), hx(digest), hx(der)), "1")

    # ---- Makoto signs, openssl verifies --------------------------------------------
    c.notes["makoto-sign"] = []
    for d, pub in keys:
        for _ in range(n_msgs):
            msg = bytes(rng.randrange(256) for _ in range(rng.randrange(0, 300)))
            digest = hashlib.sha256(msg).digest()
            k = ref.rfc6979_k(d, digest)
            r, s = ref.sign(d, digest, k)
            raw = b32(r) + b32(s)
            c.add("makoto-sign/message-rfc6979", "G %s %s" % (hx(b32(d)), hx(msg)), "1 " + raw.hex())
            c.add("makoto-sign/prehashed-rfc6979", "R %s %s" % (hx(b32(d)), hx(digest)), "1 " + raw.hex())
            c.add("makoto-sign/nonce", "K %s %s" % (hx(b32(d)), hx(digest)), "1 " + b32(k).hex())
            c.notes["makoto-sign"].append((pub, msg, ref.der_signature(r, s)))
            kk = rng.randrange(1, N)
            r2, s2 = ref.sign(d, digest, kk)
            c.add("makoto-sign/supplied-k", "S %s %s %s" % (hx(b32(d)), hx(digest), hx(b32(kk))),
                  "1 " + (b32(r2) + b32(s2)).hex())
    for bad_k in [0, N, N + 1, 2**256 - 1]:
        d = keys[0][0]
        c.add("makoto-sign/invalid-k", "S %s %s %s" % (hx(b32(d)), hx(bytes(32)), hx(b32(bad_k))), "0")
    for bad_d in [0, N, 2**256 - 1]:
        c.add("makoto-sign/invalid-secret", "S %s %s %s" % (hx(b32(bad_d)), hx(bytes(32)), hx(b32(7))), "0")
        c.add("makoto-sign/invalid-secret", "R %s %s" % (hx(b32(bad_d)), hx(bytes(32))), "0")
        c.add("makoto-sign/invalid-secret", "K %s %s" % (hx(b32(bad_d)), hx(bytes(32))), "0")
        c.add("makoto-sign/invalid-secret", "G %s %s" % (hx(b32(bad_d)), hx(b"abc")), "0")
    # nonces for digests at and above n and for edge secrets
    for d in [1, 2, N - 1, keys[0][0]]:
        for digest in [bytes(32), b32(N), b32(N - 1), b"\xff" * 32, os.urandom(32)]:
            c.add("rfc6979/nonce-edge", "K %s %s" % (hx(b32(d)), hx(digest)), "1 " + b32(ref.rfc6979_k(d, digest)).hex())

    # ---- RFC 6979 A.2.5 known answers (P-256, SHA-256) -----------------------------
    a25_x = 0xC9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721
    a25_u = ("0460FED4BA255A9D31C961EB74C6356D68C049B8923B61FA6CE669622E60F29FB6"
             "7903FE1008B8BC99A41AE9E95628BC64F2F1B20C2D7E9F5177A3C294D4462299").lower()
    a25 = [
        (b"sample", "A6E3C57DD01ABE90086538398355DD4C3B17AA873382B0F24D6129493D8AAD60",
         "EFD48B2AACB6A8FD1140DD9CD45E81D69D2C877B56AAF991C34D0EA84EAF3716",
         "F7CB1C942D657C41D436C7A1B6E29F65F3E900DBB9AFF4064DC4AB2F843ACDA8"),
        (b"test", "D16B6AE827F17175E040871A1C7EC3500192C4C92677336EC2537ACAEE0008E0",
         "F1ABB023518351CD71D881567B1EA663ED3EFCF6C5132B354F28D3B0B7D38367",
         "019F4113742A2B14BD25926B49C649155F267E60D3814B4C0CC84250E46F0083"),
    ]
    c.add("rfc6979/A.2.5", "P " + hx(b32(a25_x)), "1 " + a25_u)
    for msg, k, r, s in a25:
        digest = hashlib.sha256(msg).digest()
        c.add("rfc6979/A.2.5", "K %s %s" % (hx(b32(a25_x)), hx(digest)), "1 " + k.lower())
        c.add("rfc6979/A.2.5", "R %s %s" % (hx(b32(a25_x)), hx(digest)), "1 " + (r + s).lower())
        c.add("rfc6979/A.2.5", "G %s %s" % (hx(b32(a25_x)), hx(msg)), "1 " + (r + s).lower())
        c.add("rfc6979/A.2.5", "M %s %s %s %s" % (a25_u, hx(msg), r.lower(), s.lower()), "1")

    # ---- p256 0.13.2 known answers (crate_vectors.py) -----------------------------
    for d, qx, qy, k, m, r, s in cv.ECDSA_TEST_VECTORS:
        c.add("crate/fips-sign-supplied-k", "S %s %s %s" % (d, m, k), "1 " + r + s)
        c.add("crate/fips-derive", "P " + d, "1 04" + qx + qy)
        c.add("crate/fips-verify", "V 04%s%s %s %s %s" % (qx, qy, m, r, s), "1")
    for msg, rs in cv.RFC6979_SIGN:
        c.add("crate/rfc6979-sign", "G %s %s" % (cv.RFC6979_KEY, hx(msg)), "1 " + rs)
    c.add("crate/sha384-prehash-sign",
          "R %s %s" % (cv.RFC6979_KEY, hx(hashlib.sha384(b"test").digest()[:32])), "1 " + cv.SHA384_SIGN)
    qx, qy, dg, r, s = cv.SHA384_VERIFY
    c.add("crate/sha384-prehash-verify", "V 04%s%s %s %s %s" % (qx, qy, dg[:64], r, s), "1")

    # ---- digests >= n: the nonce takes the digest bytes as they are (p256 0.13) -----
    # REVIEW/crypto F1. Each case first shows that it separates the two readings of RFC 6979
    # (the crate's and the strict one, which reduces the digest), then asks for the nonce and
    # the signature; openssl verifies every such signature over the raw digest below.
    c.notes["digest-ge-n"] = []
    ge_n = [b32(N), b32(N + 1), b32(N + 5), b32(2**256 - 1), b32(N + 0x10000)] + \
        [b32(rng.randrange(N, 2**256)) for _ in range(6)]
    for d, pub in [(int(cv.RFC6979_KEY, 16), None)] + keys[:4]:
        if pub is None:
            pub = ref.sec1_uncompressed(ref.scalar_mult(d, ref.G))
        for digest in ge_n:
            k = ref.rfc6979_k(d, digest)
            strict = ref.rfc6979_k_strict(d, digest)
            assert k != strict and strict == ref.rfc6979_k(d, b32(int.from_bytes(digest, "big") - N))
            r, s = ref.sign(d, digest, k)
            c.add("rfc6979/digest-ge-n-nonce", "K %s %s" % (hx(b32(d)), hx(digest)), "1 " + b32(k).hex())
            c.add("rfc6979/digest-ge-n-sign", "R %s %s" % (hx(b32(d)), hx(digest)), "1 " + (b32(r) + b32(s)).hex())
            c.notes["digest-ge-n"].append((pub, digest, len(c.cases) - 1))

    # ---- negative verification ----------------------------------------------------
    for pub, digest, r, s, msg in sigs[: max(8, len(sigs) // 2)]:
        for _ in range(3):
            bit = rng.randrange(256)
            dg = bytearray(digest)
            dg[bit // 8] ^= 1 << (bit % 8)
            c.add("negative/digest-bit", "V %s %s %s %s" % (hx(pub), hx(bytes(dg)), hx(b32(r)), hx(b32(s))),
                  "1" if ref.verify(pub, bytes(dg), r, s) else "0")
            for which in ("r", "s"):
                rr, ss = r, s
                if which == "r":
                    rr ^= 1 << bit
                else:
                    ss ^= 1 << bit
                exp = "1" if ref.verify(pub, digest, rr, ss) else "0"
                c.add("negative/%s-bit" % which, "V %s %s %s %s" % (hx(pub), hx(digest), hx(b32(rr)), hx(b32(ss))), exp)
            kb = bytearray(pub)
            pos = rng.randrange(1, 65)
            kb[pos] ^= 1 << rng.randrange(8)
            c.add("negative/key-bit", "V %s %s %s %s" % (hx(bytes(kb)), hx(digest), hx(b32(r)), hx(b32(s))),
                  "1" if ref.verify(bytes(kb), digest, r, s) else "0")
        mb = bytearray(msg or b"\x00")
        mb[0] ^= 0x80
        c.add("negative/message", "M %s %s %s %s" % (hx(pub), hx(bytes(mb)), hx(b32(r)), hx(b32(s))),
              "1" if ref.verify(pub, hashlib.sha256(bytes(mb)).digest(), r, s) else "0")
    pub, digest, r, s, _ = sigs[0]
    for rr, ss, label in [(0, s, "r=0"), (r, 0, "s=0"), (N, s, "r=n"), (r, N, "s=n"), (r + N if r + N < 2**256 else r, s, "r+n"),
                          (r, s + N if s + N < 2**256 else s, "s+n"), (2**256 - 1, s, "r=max"), (r, 2**256 - 1, "s=max"),
                          (P, s, "r=p"), (0, 0, "zero")]:
        if (rr, ss) == (r, s):
            continue
        c.add("negative/range", "V %s %s %s %s" % (hx(pub), hx(digest), hx(b32(rr)), hx(b32(ss))), "0")
        c.add("negative/range", "L %s %s %s %s" % (hx(pub), hx(digest), hx(b32(rr)), hx(b32(ss))), "0")
    for sig in (b32(r) + b32(s))[:63], b32(r) + b32(s) + b"\x00", b"":
        c.add("negative/raw-length", "W %s %s %s" % (hx(pub), hx(digest), hx(sig)), "0")

    # ---- invalid public keys -------------------------------------------------------
    pt = ref.sec1_decode(pub)
    x, y = pt
    bad_keys = {
        "off-curve y+1": b"\x04" + b32(x) + b32((y + 1) % P),
        "off-curve x+1": b"\x04" + b32((x + 1) % P) + b32(y),
        "identity 00": b"\x00",
        "identity 65 zero": bytes(65),
        "04 zero coordinates": b"\x04" + bytes(64),
        "tag 05": b"\x05" + pub[1:],
        "hybrid 06": b"\x06" + pub[1:],
        "hybrid 07": b"\x07" + pub[1:],
        "compressed tag 04": b"\x04" + pub[1:33],
        "length 64": pub[1:],
        "length 66": pub + b"\x00",
        "length 34": ref.sec1_compressed(pt) + b"\x00",
        "length 32": ref.sec1_compressed(pt)[1:],
        "empty": b"",
        "y = p": b"\x04" + b32(x) + b32(P),
        "x = p": b"\x04" + b32(P) + b32(y),
        "y + p": b"\x04" + b32(x) + b32(y + P) if y + P < 2**256 else b"\x04" + b32(x) + b32(2**256 - 1),
        "compressed x = p": b"\x02" + b32(P),
        "compressed x = 2^256-1": b"\x03" + b"\xff" * 32,
    }
    # a non-residue x for the compressed form
    nx = 1
    while ref.sqrt_mod_p((nx ** 3 + ref.A * nx + ref.B) % P) is not None:
        nx += 1
    bad_keys["compressed non-residue x"] = b"\x02" + b32(nx)
    bad_keys["compressed non-residue x odd"] = b"\x03" + b32(nx)
    # x + p for a small x on the curve (a non-canonical encoding of a valid point)
    sx = 0
    while ref.sqrt_mod_p((sx ** 3 + ref.A * sx + ref.B) % P) is None:
        sx += 1
    sy = ref.sqrt_mod_p((sx ** 3 + ref.A * sx + ref.B) % P)
    bad_keys["non-canonical x + p"] = b"\x04" + b32(sx + P) + b32(sy)
    bad_keys["non-canonical compressed x + p"] = bytes([2 | (sy & 1)]) + b32(sx + P)
    for label, key in bad_keys.items():
        assert ref.sec1_decode(key) is None, label
        c.add("invalid-key/" + label, "A " + hx(key), "0")
        c.add("invalid-key/" + label, "U " + hx(key), "0")
        c.add("invalid-key/" + label, "C " + hx(key), "0")
        c.add("invalid-key/" + label, "V %s %s %s %s" % (hx(key), hx(digest), hx(b32(r)), hx(b32(s))), "0")
        if len(key) == 65 and key[0] == 4:
            c.add("invalid-key/" + label, "J %s %s" % (hx(key[1:33]), hx(key[33:])), "0")
    # small valid x and its two lifts
    small = (sx, sy)
    for tag_pt in (small, neg_point(small)):
        c.add("keys/small-x", "U " + hx(ref.sec1_compressed(tag_pt)), "1 " + ref.sec1_uncompressed(tag_pt).hex())
        c.add("keys/small-x", "C " + hx(ref.sec1_uncompressed(tag_pt)), "1 " + ref.sec1_compressed(tag_pt).hex())

    # ---- DER: strictness ----------------------------------------------------------
    good = ref.der_signature(r, s)
    ri = ref.der_integer(r)
    si = ref.der_integer(s)

    def seq(body, length=None):
        return b"\x30" + bytes([len(body) if length is None else length]) + body

    def int_raw(content):
        return b"\x02" + bytes([len(content)]) + content

    rb = b32(r).lstrip(b"\x00")
    der_cases = {
        "long-form outer length": b"\x30\x81" + bytes([len(ri + si)]) + ri + si,
        "indefinite length": b"\x30\x80" + ri + si + b"\x00\x00",
        "trailing byte": good + b"\x00",
        "outer length too long": seq(ri + si, len(ri + si) + 1),
        "outer length too short": seq(ri + si, len(ri + si) - 1),
        "wrong outer tag 31": b"\x31" + good[1:],
        "wrong inner tag": seq(b"\x03" + ri[1:] + si),
        "non-minimal r": seq(int_raw(b"\x00" + rb if rb[0] < 0x80 else b"\x00\x00" + rb) + si),
        "negative r": seq(int_raw(rb if rb[0] >= 0x80 else bytes([rb[0] | 0x80]) + rb[1:]) + si),
        "empty r": seq(b"\x02\x00" + si),
        "r 33 bytes nonzero lead": seq(int_raw(b"\x01" + b32(r)) + si),
        "r 34 bytes": seq(int_raw(b"\x00\x00" + b32(r | (1 << 255))) + si),
        "only one integer": seq(ri),
        "three integers": seq(ri + si + si),
        "s length past end": seq(ri + b"\x02" + bytes([len(si)]) + si[2:-1]),
        "empty": b"",
        "too short": b"\x30\x06\x02\x01\x01\x02\x01",
    }
    for label, der in der_cases.items():
        assert ref.der_parse(der) is None, label
        c.add("der/reject " + label, "E " + hx(der), "0")
        c.add("der/reject " + label, "D %s %s %s" % (hx(pub), hx(digest), hx(der)), "0")
    c.notes["der-ossl"] = [(label, der) for label, der in der_cases.items()]
    c.notes["der-ossl-key"] = (pub, digest)
    # accepted encodings around the boundaries
    for v_r, v_s in [(0, 0), (1, 1), (0x7F, 0x80), (2**255, 2**255 - 1), (2**256 - 1, 1), (2**248, 0xFF), (N - 1, N)]:
        der = ref.der_signature(v_r, v_s)
        assert ref.der_parse(der) == (v_r, v_s)
        c.add("der/boundary", "E " + hx(der), "1 " + (b32(v_r) + b32(v_s)).hex())
        c.add("der/boundary", "F " + hx(b32(v_r) + b32(v_s)), "1 " + der.hex())

    # ---- hand-derived edge cases (Wycheproof style) --------------------------------
    edge_cases = []
    # verification point with x >= n: r = x - n
    tries = 0
    while len([e for e in edge_cases if e[0] == "x(R) >= n"]) < 4 and tries < 200:
        tries += 1
        f = forge_with_x(rng.randrange(N, P), rng)
        if f:
            edge_cases.append(("x(R) >= n",) + f)
    # chosen small r values and r = n - 1 when on the curve
    for xv in [1, 2, 3, 4, 5, 6, 7, 8, N - 1, N - 2, P - 1, P - 3]:
        f = forge_with_x(xv, rng)
        if f:
            edge_cases.append(("chosen x(R)=%s" % ("n-1" if xv == N - 1 else "n-2" if xv == N - 2 else
                                                    "p-1" if xv == P - 1 else "p-3" if xv == P - 3 else xv),) + f)
    for label, q, digest_e, re_, se_ in edge_cases:
        qb = ref.sec1_uncompressed(q)
        assert ref.verify(qb, digest_e, re_, se_)
        c.add("edge/" + label, "V %s %s %s %s" % (hx(qb), hx(digest_e), hx(b32(re_)), hx(b32(se_))), "1")
        c.add("edge/" + label, "D %s %s %s" % (hx(qb), hx(digest_e), hx(ref.der_signature(re_, se_))), "1")
        # the same r shifted by n must fail
        if re_ + N < 2**256:
            c.add("edge/" + label + " r+n", "V %s %s %s %s" % (hx(qb), hx(digest_e), hx(b32(re_ + N)), hx(b32(se_))), "0")
    c.notes["edge-ossl"] = [(ref.sec1_uncompressed(q), dg, ref.der_signature(rr, ss)) for _, q, dg, rr, ss in edge_cases]
    # u1 G + u2 Q = identity: Q = -G and z = r
    q_neg = ref.sec1_uncompressed(ref.scalar_mult(N - 1, ref.G))
    for _ in range(3):
        rv = rng.randrange(1, N)
        sv = rng.randrange(1, N)
        assert not ref.verify(q_neg, b32(rv), rv, sv)
        c.add("edge/identity result", "V %s %s %s %s" % (hx(q_neg), hx(b32(rv)), hx(b32(rv)), hx(b32(sv))), "0")
    # Q = G, Q = 2G with valid signatures; s at the low-S boundary
    for dv in [1, 2, N - 1]:
        qb = ref.sec1_uncompressed(ref.scalar_mult(dv, ref.G))
        for target_s in [1, 2, N // 2, N // 2 + 1, N - 1]:
            kv = rng.randrange(1, N)
            rv = ref.scalar_mult(kv, ref.G)[0] % N
            z = (target_s * kv - rv * dv) % N
            digest_e = b32(z)
            assert ref.verify(qb, digest_e, rv, target_s)
            args = "%s %s %s %s" % (hx(qb), hx(digest_e), hx(b32(rv)), hx(b32(target_s)))
            c.add("edge/chosen s", "V " + args, "1")
            c.add("edge/low-s boundary", "L " + args, "1" if target_s <= N // 2 else "0")
    # Verification adds multiples of G and of Q with formulas that must notice equal and
    # opposite points. With Q a small multiple of G and small u1 and u2 such sums occur at
    # every stage; s = r / u2 and z = u1 s give the chosen pair.
    small = [0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, N - 1, N - 2, N - 3, N - 5, N - 16]
    for dv in [1, 2, 3, 5, 7, 15, 16, 17, 31, N - 1, N - 2, N - 3, N - 15, N - 16]:
        qb = ref.sec1_uncompressed(ref.scalar_mult(dv, ref.G))
        for u1 in small:
            for u2 in small[1:]:
                total = (u1 + u2 * dv) % N
                rv = ref.scalar_mult(total, ref.G)[0] % N if total else rng.randrange(1, N)
                sv = rv * ref.inv(u2, N) % N
                digest_e = b32(u1 * sv % N)
                c.add("exceptional/" + ("sum" if total else "identity"),
                      "V %s %s %s %s" % (hx(qb), hx(digest_e), hx(b32(rv)), hx(b32(sv))), "1" if total else "0")
                if total:
                    c.add("exceptional/other r", "V %s %s %s %s" % (hx(qb), hx(digest_e), hx(b32(rv % (N - 1) + 1)), hx(b32(sv))), "0")
    # Signing adds the four quarters of k with complete formulas: k whose quarters are
    # equal, zero or full.
    quarters = [0, 1, 2, 15, 16, 2**60, 2**63, 2**64 - 1]
    for _ in range(120):
        kv = sum(rng.choice(quarters) << (64 * i) for i in range(4)) % N
        if kv:
            c.add("exceptional/quarters", "P " + hx(b32(kv)),
                  "1 " + ref.sec1_uncompressed(ref.scalar_mult(kv, ref.G)).hex())
    # digest zero: u1 = 0
    d0, pub0 = keys[0]
    k0 = rng.randrange(1, N)
    r0, s0 = ref.sign(d0, bytes(32), k0)
    c.add("edge/digest zero", "S %s %s %s" % (hx(b32(d0)), hx(bytes(32)), hx(b32(k0))), "1 " + (b32(r0) + b32(s0)).hex())
    c.add("edge/digest zero", "V %s %s %s %s" % (hx(pub0), hx(bytes(32)), hx(b32(r0)), hx(b32(s0))), "1")
    c.add("edge/digest n", "V %s %s %s %s" % (hx(pub0), hx(b32(N)), hx(b32(r0)), hx(b32(s0))), "1")
    return c


def run_driver(driver, commands):
    data = ("\n".join(commands) + "\n").encode()
    out = subprocess.run([driver], input=data, capture_output=True, timeout=3600)
    if out.returncode != 0:
        sys.stderr.write(out.stderr.decode(errors="replace"))
        raise SystemExit("driver exited with %d" % out.returncode)
    lines = out.stdout.decode().split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    return lines


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--driver", required=True, help="path to the built p256_conformance binary")
    ap.add_argument("--seed", type=int, default=6979)
    ap.add_argument("--keys", type=int, default=12)
    ap.add_argument("--messages", type=int, default=6)
    ap.add_argument("--scalars", type=int, default=200)
    args = ap.parse_args()

    ref.self_test()
    rng = random.Random(args.seed)
    work = tempfile.mkdtemp(prefix="p256-conf-")
    try:
        ossl = OpenSSL(work)
        corpus = build(rng, ossl, args.keys, args.messages, args.scalars)
        results = run_driver(args.driver, [cmd for _, cmd, _ in corpus.cases])
        if len(results) != len(corpus.cases):
            raise SystemExit("driver answered %d of %d commands" % (len(results), len(corpus.cases)))
        per = {}
        bad = 0
        for (cat, cmd, exp), got in zip(corpus.cases, results):
            top = cat.split("/")[0]
            agree, total = per.get(top, (0, 0))
            ok = got == exp
            per[top] = (agree + ok, total + 1)
            if not ok:
                bad += 1
                if bad <= 20:
                    print("MISMATCH [%s]\n  cmd: %s\n  exp: %s\n  got: %s" % (cat, cmd[:200], exp[:200], got[:200]))

        # openssl verifies what Makoto signed (compare the DER Makoto produced too)
        ossl_ok = 0
        for pub, msg, der in corpus.notes["makoto-sign"]:
            if ossl.verify_msg(pub, msg, der):
                ossl_ok += 1
            else:
                bad += 1
                print("MISMATCH openssl rejected a Makoto signature", pub.hex(), msg.hex(), der.hex())
        per["openssl-verifies-makoto"] = (ossl_ok, len(corpus.notes["makoto-sign"]))
        # openssl agrees that the malformed DER variants are not acceptable signatures
        pub, digest = corpus.notes["der-ossl-key"]
        rej = 0
        for label, der in corpus.notes["der-ossl"]:
            if not ossl.verify_digest(pub, digest, der):
                rej += 1
            else:
                print("NOTE openssl accepted malformed DER variant:", label)
        per["openssl-rejects-bad-der"] = (rej, len(corpus.notes["der-ossl"]))
        # openssl agrees with the hand-derived edge signatures
        acc = 0
        for qb, dg, der in corpus.notes["edge-ossl"]:
            if ossl.verify_digest(qb, dg, der):
                acc += 1
            else:
                bad += 1
                print("MISMATCH openssl rejected a hand-derived edge signature", qb.hex(), dg.hex(), der.hex())
        per["openssl-accepts-edge"] = (acc, len(corpus.notes["edge-ossl"]))
        # openssl verifies the signatures the driver returned for digests >= n (raw digest
        # input to pkeyutl, so openssl reduces the digest itself)
        ge = 0
        for qb, dg, idx in corpus.notes["digest-ge-n"]:
            got = results[idx].split(" ")
            raw = bytes.fromhex(got[1]) if len(got) == 2 and got[0] == "1" and len(got[1]) == 128 else None
            der = ref.der_signature(int.from_bytes(raw[:32], "big"), int.from_bytes(raw[32:], "big")) if raw else b""
            if raw and ossl.verify_digest(qb, dg, der):
                ge += 1
            else:
                bad += 1
                print("MISMATCH openssl rejected a signature over a digest >= n", qb.hex(), dg.hex(), der.hex())
        per["openssl-verifies-digest-ge-n"] = (ge, len(corpus.notes["digest-ge-n"]))

        width = max(len(k) for k in per)
        for k in sorted(per):
            a, t = per[k]
            print("%-*s %5d / %5d" % (width, k, a, t))
        total = sum(t for _, t in per.values())
        agree = sum(a for a, _ in per.values())
        print("total %d / %d agree; %d openssl invocations" % (agree, total, ossl.calls))
        if bad:
            raise SystemExit("%d disagreements" % bad)
    finally:
        shutil.rmtree(work, ignore_errors=True)


if __name__ == "__main__":
    main()
