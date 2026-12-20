#!/usr/bin/env python3.12
"""Differential test of libraries/pem against OpenSSL-generated keys, Python's
base64 module and a reference of the strict profile.

Three oracles:
  * independent: keys generated here with the openssl CLI (throwaway, never reused);
    the raw key bytes come from `openssl pkey -text`, the PEM text from openssl's own
    writer, and every variant built here is first checked to be accepted (or refused)
    by `openssl pkey` as documented below;
  * independent: `strict_accepts()`, a regex plus base64.b64decode(validate=True) and a
    canonical re-encode, decides PEM acceptance without the reference's scan;
  * `reference()`: the documented profile written again in Python, checked step by
    step in the same order, so that error codes can be compared.

Short P-256 scalars (REVIEW/crypto F2) are also checked without `reference()`: the
scalar and point openssl reads from each 24..32-byte form must be what the harness
prints, and `p256_0_13_scalar()` (elliptic-curve 0.13.8 `SecretKey::from_slice`)
decides which lengths and values are accepted.

Usage (from libraries/pem):
  $K --package conformance build
  python3.12 -I conformance/compare.py [--quick] [--seed N] [--keys N] [--show N]
"""

import argparse
import base64
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
BINARY = os.path.join(HERE, "target", "debug", "pem_vectors")
OPENSSL = shutil.which("openssl") or "/opt/homebrew/bin/openssl"

FRAMING, LABEL, LINE, BASE64, CANONICAL, BUFFER, TAG, LENGTH, TRAILING, ALGORITHM, VERSION, KEY = range(1, 13)

ED_SPKI = bytes([48, 42, 48, 5, 6, 3, 43, 101, 112, 3, 33, 0])
ED_PKCS8 = bytes([48, 46, 2, 1, 0, 48, 5, 6, 3, 43, 101, 112, 4, 34, 4, 32])
ED_PKCS8_V2 = bytes([48, 81, 2, 1, 1, 48, 5, 6, 3, 43, 101, 112, 4, 34, 4, 32])
ED_V2_MIDDLE = bytes([129, 33, 0])
P256_SPKI = bytes([48, 89, 48, 19, 6, 7, 42, 134, 72, 206, 61, 2, 1, 6, 8, 42, 134, 72, 206, 61, 3, 1, 7, 3, 66, 0, 4])
P256_ALG = bytes([6, 7, 42, 134, 72, 206, 61, 2, 1, 6, 8, 42, 134, 72, 206, 61, 3, 1, 7])
P256_CURVE = bytes([6, 8, 42, 134, 72, 206, 61, 3, 1, 7])
N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551

OP_DECODE, OP_ENCODE, OP_ED_PUB, OP_ED_PRIV, OP_P_PUB, OP_P_PRIV, OP_P_SEC1 = 1, 2, 3, 4, 5, 6, 7
OP_ED_PUB_PEM, OP_ED_PRIV_PEM, OP_P_PUB_PEM, OP_P_PRIV_PEM, OP_P_SEC1_PEM, OP_TLV, OP_LEN = 8, 9, 10, 11, 12, 13, 14

# ---------------------------------------------------------------------------------------
# Reference
# ---------------------------------------------------------------------------------------

LABEL_RE = re.compile(rb"[!-,.-~]+(?:[- ][!-,.-~]+)*")


def label_ok(label):
    return 1 <= len(label) <= 64 and LABEL_RE.fullmatch(label) is not None


def b64val(c):
    if 65 <= c <= 90:
        return c - 65
    if 97 <= c <= 122:
        return c - 71
    if 48 <= c <= 57:
        return c + 4
    if c == 43:
        return 62
    if c == 47:
        return 63
    return 64


def ref_body(body):
    """Scan of the body lines, in the order of `body()` in pem.mkt."""
    if len(body) < 5 or body[-1] != 10:
        return LINE
    chars = col = pad = 0
    data = []
    for o, c in enumerate(body):
        if c == 10:
            if col == 0:
                return LINE
            if o + 1 != len(body) and col != 64:
                return LINE
            col = 0
            continue
        if col == 64:
            return LINE
        if c == 61:
            if pad == 2:
                return BASE64
            pad += 1
        else:
            if pad > 0:
                return BASE64
            if b64val(c) == 64:
                return LINE if c == 13 else BASE64
        data.append(c)
        chars += 1
        col += 1
    if chars % 4 != 0 or chars < 4:
        return BASE64
    if pad == 1 and b64val(data[-2]) % 4 != 0:
        return CANONICAL
    if pad == 2 and b64val(data[-3]) % 16 != 0:
        return CANONICAL
    return base64.b64decode(bytes(data), validate=True)


def ref_decode(text, label, cap):
    if not label_ok(label):
        return LABEL
    n = len(label)
    if len(text) < 37 + 2 * n:
        return FRAMING
    if not text.startswith(b"-----BEGIN "):
        return FRAMING
    if text[11:11 + n] != label:
        return LABEL
    if text[11 + n:16 + n] != b"-----" or text[16 + n] != 10:
        return FRAMING
    f = len(text) - (15 + n)
    if text[f:f + 9] != b"-----END ":
        return FRAMING
    if text[f + 9:f + 9 + n] != label:
        return LABEL
    if text[f + 9 + n:f + 14 + n] != b"-----" or text[-1] != 10:
        return FRAMING
    r = ref_body(text[17 + n:f])
    if isinstance(r, int):
        return r
    if len(r) > cap:
        return BUFFER
    return r


def wrap64(s):
    return b"".join(s[i:i + 64] + b"\n" for i in range(0, len(s), 64))


def pem_text(label, der):
    return b"-----BEGIN " + label + b"-----\n" + wrap64(base64.b64encode(der)) + b"-----END " + label + b"-----\n"


PEM_RE = re.compile(rb"-----BEGIN ([^\n]*)-----\n((?:[A-Za-z0-9+/=]{64}\n)*[A-Za-z0-9+/=]{1,64}\n)-----END ([^\n]*)-----\n")


def strict_accepts(text, label):
    """Independent acceptance predicate of `decode` (no buffer limit)."""
    if not label_ok(label):
        return None
    m = PEM_RE.fullmatch(text)
    if not m or m.group(1) != label or m.group(3) != label:
        return None
    try:
        der = base64.b64decode(m.group(2).replace(b"\n", b""), validate=True)
    except Exception:
        return None
    if not der or wrap64(base64.b64encode(der)) != m.group(2):
        return None
    return der


def encoded_len(l, n):
    if not (1 <= l <= 64 and 1 <= n <= 16777216):
        return 0
    c = 4 * ((n + 2) // 3)
    return 32 + 2 * l + c + (c + 63) // 64


def read_tlv(d, at, limit):
    if limit > len(d) or at >= limit or limit - at < 2:
        return None
    tag = d[at]
    if tag % 32 == 31:
        return None
    l0 = d[at + 1]
    start, ln = at + 2, l0
    if l0 >= 128:
        k = l0 - 128
        if k < 1 or k > 4 or limit - at - 2 < k:
            return None
        if d[at + 2] == 0:
            return None
        v = int.from_bytes(d[at + 2:at + 2 + k], "big")
        if v < 128:
            return None
        start, ln = at + 2 + k, v
    if ln > limit - start:
        return None
    return (tag, start, start + ln)


def ref_ed_pub(d, cap):
    if len(d) != 44:
        return LENGTH
    if not d.startswith(ED_SPKI):
        return ALGORITHM
    if cap < 32:
        return BUFFER
    return (32, d[12:44], None)


def ref_ed_priv(d, cap1, cap2):
    if len(d) == 48:
        if not d.startswith(ED_PKCS8):
            return ALGORITHM
        if cap1 < 32:
            return BUFFER
        return (0, d[16:48], b"")
    if len(d) != 83:
        return LENGTH
    if not d.startswith(ED_PKCS8_V2):
        return ALGORITHM
    if d[48:51] != ED_V2_MIDDLE:
        return KEY
    if cap1 < 32 or cap2 < 32:
        return BUFFER
    return (32, d[16:48], d[51:83])


def ref_p_pub(d, cap):
    if len(d) != 91:
        return LENGTH
    if not d.startswith(P256_SPKI):
        return ALGORITHM
    if cap < 65:
        return BUFFER
    return (65, d[26:91], None)


def ref_ec_key(d, s, e):
    seq = read_tlv(d, s, e)
    if not seq or seq[0] != 48:
        return TAG
    if seq[2] != e:
        return TRAILING
    ver = read_tlv(d, seq[1], seq[2])
    if not ver or ver[0] != 2:
        return TAG
    if ver[2] - ver[1] != 1 or d[ver[1]] != 1:
        return VERSION
    pk = read_tlv(d, ver[2], seq[2])
    if not pk or pk[0] != 4:
        return TAG
    if not 24 <= pk[2] - pk[1] <= 32 or not 0 < int.from_bytes(d[pk[1]:pk[2]], "big") < N:
        return KEY
    at = pk[2]
    if at < seq[2] and d[at] == 0xA0:
        params = read_tlv(d, at, seq[2])
        if not params:
            return LENGTH
        if params[2] - params[1] != 10 or d[params[1]:params[2]] != P256_CURVE:
            return ALGORITHM
        at = params[2]
    public = None
    if at < seq[2] and d[at] == 0xA1:
        wrap = read_tlv(d, at, seq[2])
        if not wrap:
            return LENGTH
        bits = read_tlv(d, wrap[1], wrap[2])
        if not bits or bits[0] != 3 or bits[2] != wrap[2]:
            return TAG
        if bits[2] - bits[1] != 66 or d[bits[1]] != 0 or d[bits[1] + 1] != 4:
            return KEY
        public = d[bits[1] + 1:bits[2]]
        at = wrap[2]
    if at != seq[2]:
        return TRAILING
    return (d[pk[1]:pk[2]].rjust(32, b"\x00"), public)


def ec_out(k, cap1, cap2):
    if isinstance(k, int):
        return k
    if cap1 < 32 or cap2 < 65:
        return BUFFER
    scalar, public = k
    if public is None:
        return (0, scalar, b"")
    return (65, scalar, public)


def ref_p_priv(d, cap1, cap2):
    if len(d) < 59:
        return TAG
    outer = read_tlv(d, 0, len(d))
    if not outer or outer[0] != 48:
        return TAG
    if outer[2] != len(d):
        return TRAILING
    ver = read_tlv(d, outer[1], outer[2])
    if not ver or ver[0] != 2:
        return TAG
    if ver[2] - ver[1] != 1 or d[ver[1]] != 0:
        return VERSION
    alg = read_tlv(d, ver[2], outer[2])
    if not alg or alg[0] != 48:
        return TAG
    if alg[2] - alg[1] != 19 or d[alg[1]:alg[2]] != P256_ALG:
        return ALGORITHM
    octet = read_tlv(d, alg[2], outer[2])
    if not octet or octet[0] != 4:
        return TAG
    if octet[2] != outer[2]:
        return TRAILING
    return ec_out(ref_ec_key(d, octet[1], octet[2]), cap1, cap2)


def ref_p_sec1(d, cap1, cap2):
    if len(d) < 31:
        return TAG
    return ec_out(ref_ec_key(d, 0, len(d)), cap1, cap2)


def with_pem(label, text, f):
    r = ref_decode(text, label, 256)
    if isinstance(r, int):
        return r
    return f(r)


def fmt_out(r, c1, c2, kind):
    """Expected harness line for a key function: buffers start as 0xAA."""
    if isinstance(r, int):
        return "E %d" % r
    n, a, b = r
    one = bytearray(b"\xaa" * c1)
    one[:len(a)] = a
    if kind == 1:
        return "O %d %s -" % (n, one.hex() or "-")
    two = bytearray(b"\xaa" * c2)
    two[:len(b)] = b
    return "O %d %s %s" % (n, one.hex() or "-", two.hex() or "-")


def reference(op, label, cap, d):
    c1, c2 = min(cap, 40), min(cap, 70)
    if op == OP_DECODE:
        r = ref_decode(d, label, min(cap, 8192))
        return "E %d" % r if isinstance(r, int) else "O %d %s -" % (len(r), r.hex())
    if op == OP_ENCODE:
        if not label_ok(label):
            return "E %d" % LABEL
        if not 1 <= len(d) <= 16777216:
            return "E %d" % LENGTH
        t = pem_text(label, d)
        if len(t) > min(cap, 16384):
            return "E %d" % BUFFER
        return "O %d %s -" % (len(t), t.hex())
    if op in (OP_ED_PUB, OP_P_PUB, OP_ED_PUB_PEM, OP_P_PUB_PEM):
        cc = c1 if op in (OP_ED_PUB, OP_ED_PUB_PEM) else c2
        f = ref_ed_pub if op in (OP_ED_PUB, OP_ED_PUB_PEM) else ref_p_pub
        if op in (OP_ED_PUB, OP_P_PUB):
            r = f(d, cc)
        else:
            r = with_pem(b"PUBLIC KEY", d, lambda der: f(der, cc))
        if not isinstance(r, int):
            r = (r[0], r[1], b"")
        return fmt_out(r, cc, 0, 1)
    if op == OP_ED_PRIV:
        return fmt_out(ref_ed_priv(d, c1, c2), c1, c2, 2)
    if op == OP_P_PRIV:
        return fmt_out(ref_p_priv(d, c1, c2), c1, c2, 2)
    if op == OP_P_SEC1:
        return fmt_out(ref_p_sec1(d, c1, c2), c1, c2, 2)
    if op == OP_ED_PRIV_PEM:
        return fmt_out(with_pem(b"PRIVATE KEY", d, lambda der: ref_ed_priv(der, c1, c2)), c1, c2, 2)
    if op == OP_P_PRIV_PEM:
        return fmt_out(with_pem(b"PRIVATE KEY", d, lambda der: ref_p_priv(der, c1, c2)), c1, c2, 2)
    if op == OP_P_SEC1_PEM:
        return fmt_out(with_pem(b"EC PRIVATE KEY", d, lambda der: ref_p_sec1(der, c1, c2)), c1, c2, 2)
    if op == OP_TLV:
        t = read_tlv(d, 0, len(d))
        return "T -" if t is None else "T %d %d %d" % t
    if op == OP_LEN:
        return "L %d" % encoded_len(cap, len(d))
    raise ValueError(op)


# ---------------------------------------------------------------------------------------
# OpenSSL keys (throwaway, generated per run in a temporary directory)
# ---------------------------------------------------------------------------------------


def ossl(*args, data=None):
    p = subprocess.run([OPENSSL, *args], input=data, capture_output=True)
    return p.returncode, p.stdout


def text_fields(dump):
    fields, cur = {}, None
    for line in dump.decode().splitlines():
        if line.startswith("    ") and cur:
            fields[cur] += line.strip().replace(":", "")
        elif line.rstrip().endswith(":") and not line.startswith(" "):
            cur = line.strip()[:-1]
            fields[cur] = ""
        else:
            cur = None
    return fields


def der_of(pem_bytes, label):
    return strict_accepts(pem_bytes, label)


def openssl_accepts(der, private, form="DER"):
    args = ["pkey", "-inform", form, "-noout", "-text"]
    if not private:
        args.insert(1, "-pubin")
    rc, out = ossl(*args, data=der)
    return rc == 0, out


def make_keys(count, workdir, rng):
    eds, ecs = [], []
    for i in range(count):
        priv = os.path.join(workdir, "ed%d.pem" % i)
        ossl("genpkey", "-algorithm", "ed25519", "-out", priv)
        priv_pem = open(priv, "rb").read()
        _, pub_pem = ossl("pkey", "-in", priv, "-pubout")
        _, dump = ossl("pkey", "-in", priv, "-text", "-noout")
        f = text_fields(dump)
        seed, pub = bytes.fromhex(f["priv"]), bytes.fromhex(f["pub"])
        eds.append(dict(priv_pem=priv_pem, pub_pem=pub_pem, seed=seed, pub=pub,
                        priv_der=der_of(priv_pem, b"PRIVATE KEY"), pub_der=der_of(pub_pem, b"PUBLIC KEY")))
    for i in range(count):
        priv = os.path.join(workdir, "ec%d.pem" % i)
        ossl("genpkey", "-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:P-256", "-out", priv)
        priv_pem = open(priv, "rb").read()
        _, pub_pem = ossl("pkey", "-in", priv, "-pubout")
        _, sec1_pem = ossl("ec", "-in", priv)
        _, sec1_nopub_pem = ossl("ec", "-in", priv, "-no_public")
        _, dump = ossl("pkey", "-in", priv, "-text", "-noout")
        f = text_fields(dump)
        scalar = int(f["priv"], 16).to_bytes(32, "big")
        point = bytes.fromhex(f["pub"])
        ecs.append(dict(priv_pem=priv_pem, pub_pem=pub_pem, sec1_pem=sec1_pem, sec1_nopub_pem=sec1_nopub_pem,
                        scalar=scalar, point=point,
                        priv_der=der_of(priv_pem, b"PRIVATE KEY"), pub_der=der_of(pub_pem, b"PUBLIC KEY"),
                        sec1_der=der_of(sec1_pem, b"EC PRIVATE KEY"),
                        sec1_nopub_der=der_of(sec1_nopub_pem, b"EC PRIVATE KEY")))
    return eds, ecs


# ---------------------------------------------------------------------------------------
# Short P-256 scalars (REVIEW/crypto F2)
# ---------------------------------------------------------------------------------------


def p256_0_13_scalar(b):
    """The `privateKey` OCTET STRING rule of p256 0.13, transcribed from elliptic-curve
    0.13.8 `SecretKey::from_slice` (secret_key.rs:161-172; MIN_SIZE = 24 at line 90) and
    `from_bytes` (144-152): exactly 32 bytes, or 24 to 31 bytes left-padded with zeros;
    any other length is refused; then the value must be in 1..n-1. The 32-byte scalar,
    or None when refused. Independent of `reference()`."""
    if len(b) == 32:
        padded = b
    elif 24 <= len(b) < 32:
        padded = bytes(32 - len(b)) + b
    else:
        return None
    v = int.from_bytes(padded, "big")
    return padded if 0 < v < N else None


def pkcs8_scalar(der):
    """The scalar bytes of the PKCS#8 P-256 key openssl writes, or None."""
    try:
        o = read_tlv(der, 0, len(der))
        v = read_tlv(der, o[1], o[2])
        a = read_tlv(der, v[2], o[2])
        oc = read_tlv(der, a[2], o[2])
        s = read_tlv(der, oc[1], oc[2])
        v2 = read_tlv(der, s[1], s[2])
        pk = read_tlv(der, v2[2], s[2])
        return der[pk[1]:pk[2]]
    except (TypeError, IndexError):
        return None


def openssl_short_key(src_der, source):
    """A P-256 key as openssl writes it, from a private key DER (PKCS#8 or SEC1): openssl
    computes the public point when `src_der` has none, and writes SEC1 and PKCS#8, DER
    and PEM, all with the 32-byte scalar."""
    rc1, sec1_der = ossl("ec", "-inform", "DER", "-outform", "DER", data=src_der)
    rc2, sec1_pem = ossl("ec", "-inform", "DER", "-outform", "PEM", data=src_der)
    rc3, p8_der = ossl("pkey", "-inform", "DER", "-outform", "DER", data=sec1_der)
    rc4, p8_pem = ossl("pkey", "-inform", "DER", "-outform", "PEM", data=sec1_der)
    ok, dump = openssl_accepts(sec1_der, True)
    if rc1 or rc2 or rc3 or rc4 or not ok:
        return None
    f = text_fields(dump)
    scalar = int(f["priv"], 16).to_bytes(32, "big")
    return dict(source=source, scalar=scalar, point=bytes.fromhex(f["pub"]), sec1_der=sec1_der,
                sec1_pem=sec1_pem, p8_der=p8_der, p8_pem=p8_pem,
                zeros=len(scalar) - len(scalar.lstrip(b"\x00")))


SHORT_ZEROS = (1, 2, 8, 9, 3, 7, 10, 4, 5, 6, 1, 2)


def make_short_keys(count, want, search, rng):
    """(1) Keys from `openssl genpkey` whose scalar happens to start with a zero byte
    (about 1 in 256; up to `search` keys are generated to find `want`). (2) `count`
    scalars chosen here with 1 to 10 leading zero bytes; openssl computes their public
    points and writes their encodings."""
    keys, tries = [], 0
    while sum(k["source"] == "genpkey" for k in keys) < want and tries < search:
        tries += 1
        rc, der = ossl("genpkey", "-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:P-256", "-outform", "DER")
        if rc != 0:
            break
        s = pkcs8_scalar(der)
        if s is not None and len(s) == 32 and s[0] == 0:
            k = openssl_short_key(der, "genpkey")
            if k is not None:
                keys.append(k)
    for i in range(count):
        z = SHORT_ZEROS[i % len(SHORT_ZEROS)]
        d = rng.randrange(1 << (8 * (31 - z)), 1 << (8 * (32 - z)))
        k = openssl_short_key(ec_private_key(d.to_bytes(32, "big"), None), "chosen")
        if k is not None:
            keys.append(k)
    return keys, tries


def short_forms(k):
    """(length, SEC1 with point, SEC1 without, PKCS#8 with point, PKCS#8 without) for
    every `privateKey` length that encodes the key's scalar: 24..32 bytes as far as its
    leading zeros allow (accepted by p256 0.13), and the lengths p256 0.13 refuses
    (under 24 bytes, 33 and 34 bytes with extra leading zeros)."""
    s, p, z = k["scalar"], k["point"], k["zeros"]
    out = []
    for length in list(range(32 - z, 33)) + [33, 34]:
        sb = s[32 - length:] if length <= 32 else bytes(length - 32) + s
        out.append((length, ec_private_key(sb, p), ec_private_key(sb, None),
                    pkcs8_ec(ec_private_key(sb, p, curve=None)), pkcs8_ec(ec_private_key(sb, None, curve=None))))
    return out


def short_independent(keys):
    """openssl's view of every form built here: the 32-byte forms equal openssl's own
    bytes and PEM, and openssl reads the same scalar and point from every shorter and
    longer form. Returns (problems, number of forms that openssl accepts and p256 0.13
    refuses)."""
    problems, lenient = [], 0
    for k in keys:
        s, p = k["scalar"], k["point"]
        if k["sec1_der"] != ec_private_key(s, p) or k["p8_der"] != pkcs8_ec(ec_private_key(s, p, curve=None)):
            problems.append("openssl short-scalar key layout differs from the one built here")
        if pem_text(b"EC PRIVATE KEY", k["sec1_der"]) != k["sec1_pem"] or pem_text(b"PRIVATE KEY", k["p8_der"]) != k["p8_pem"]:
            problems.append("openssl short-scalar key PEM differs from the 64-column profile")
        for length, *ders in short_forms(k):
            for der in ders:
                ok, dump = openssl_accepts(der, True)
                f = text_fields(dump) if ok else {}
                if not ok or int(f.get("priv", "0"), 16) != int.from_bytes(s, "big") or bytes.fromhex(f.get("pub", "")) != p:
                    problems.append("openssl does not read a %d-byte privateKey built here as the same key" % length)
                elif p256_0_13_scalar(der_scalar(der)) is None:
                    lenient += 1
    return sorted(set(problems)), lenient


def der_scalar(der):
    """The `privateKey` bytes of a SEC1 key or of the SEC1 key inside a PKCS#8 key built here."""
    t = read_tlv(der, 0, len(der))
    v = read_tlv(der, t[1], t[2])
    nxt = read_tlv(der, v[2], t[2])
    if nxt[0] == 0x30:  # PKCS#8: AlgorithmIdentifier, then the OCTET STRING holding the SEC1 key
        oc = read_tlv(der, nxt[2], t[2])
        return der_scalar(der[oc[1]:oc[2]])
    return der[nxt[1]:nxt[2]]


SCALAR_EDGES = [bytes(24), (1).to_bytes(24, "big"), b"\xff" * 24, b"\x00" + b"\xff" * 23, b"\xff" * 31,
                bytes(31), (1).to_bytes(31, "big"), bytes(32), (1).to_bytes(32, "big"), (N - 1).to_bytes(32, "big"),
                N.to_bytes(32, "big"), (1).to_bytes(23, "big"), b"\xff" * 23, (N - 1).to_bytes(33, "big"),
                (1).to_bytes(33, "big"), b"", b"\x01", b"\x01" * 16]


def short_corpus(keys, rng, k):
    """Records for the short-scalar keys, and checks on them that do not use
    `reference()`: (record index, scalar expected from openssl or the p256 0.13 model or
    None for a refusal, point expected or None, why)."""
    recs, checks = [], []

    def add(op, data, cap, scalar, point, why):
        checks.append((len(recs), cap, scalar, point, why))
        recs.append(rec(op, b"", cap, data))

    for key in keys:
        s, p = key["scalar"], key["point"]
        for length, sec1_p, sec1_n, p8_p, p8_n in short_forms(key):
            accept = 24 <= length <= 32
            want_s = s if accept else None
            for cap in ((8192, 32, 31) if length == 32 - min(key["zeros"], 8) else (8192,)):
                add(OP_P_SEC1, sec1_p, cap, want_s, p if accept else None, "sec1 %d-byte" % length)
                add(OP_P_PRIV, p8_p, cap, want_s, p if accept else None, "pkcs8 %d-byte" % length)
            add(OP_P_SEC1, sec1_n, 8192, want_s, None, "sec1 %d-byte, no point" % length)
            add(OP_P_PRIV, p8_n, 8192, want_s, None, "pkcs8 %d-byte, no point" % length)
            add(OP_P_SEC1_PEM, pem_text(b"EC PRIVATE KEY", sec1_p), 8192, want_s, p if accept else None, "sec1 pem %d-byte" % length)
            add(OP_P_PRIV_PEM, pem_text(b"PRIVATE KEY", p8_p), 8192, want_s, p if accept else None, "pkcs8 pem %d-byte" % length)
            add(OP_P_PRIV_PEM, pem_text(b"PRIVATE KEY", p8_n), 8192, want_s, None, "pkcs8 pem %d-byte, no point" % length)
            if accept and length < 32:
                for d in der_mutations(sec1_p, rng, k):
                    recs.append(rec(OP_P_SEC1, b"", 8192, d))
                for d in der_mutations(p8_p, rng, k):
                    recs.append(rec(OP_P_PRIV, b"", 8192, d))
                for t in pem_mutations(pem_text(b"PRIVATE KEY", p8_p), b"PRIVATE KEY", rng, k):
                    recs.append(rec(OP_P_PRIV_PEM, b"", 8192, t))
    for sb in SCALAR_EDGES:
        want_s = p256_0_13_scalar(sb)
        add(OP_P_SEC1, ec_private_key(sb, None), 8192, want_s, None, "edge sec1 %s" % sb.hex())
        add(OP_P_PRIV, pkcs8_ec(ec_private_key(sb, None, curve=None)), 8192, want_s, None, "edge pkcs8 %s" % sb.hex())
        add(OP_P_SEC1_PEM, pem_text(b"EC PRIVATE KEY", ec_private_key(sb, None, curve=None)), 8192, want_s, None,
            "edge sec1 pem %s" % sb.hex())
    return recs, checks


def short_check(line, cap, scalar, point):
    """Whether a harness line agrees with an expected scalar and point that come from
    openssl or the p256 0.13 model: refused, a buffer refusal, or exactly those bytes."""
    if scalar is None:
        return line.startswith("E ")
    c1, c2 = min(cap, 40), min(cap, 70)
    if c1 < 32 or c2 < 65:
        return line == "E %d" % BUFFER
    return line == fmt_out((65 if point else 0, scalar, point or b""), c1, c2, 2)


# ---------------------------------------------------------------------------------------
# DER construction
# ---------------------------------------------------------------------------------------


def enc_len(n, form=0):
    """DER length; form 1 adds one non-minimal leading byte, form 2 uses 0x80 (indefinite)."""
    if form == 2:
        return b"\x80"
    if n < 128 and form == 0:
        return bytes([n])
    body = n.to_bytes(max(1, (n.bit_length() + 7) // 8), "big")
    if form == 1:
        body = b"\x00" + body if n >= 128 else body
    return bytes([0x80 | len(body)]) + body


def tlv(tag, content, form=0):
    return bytes([tag]) + enc_len(len(content), form) + content


def ec_private_key(scalar, point=None, curve=P256_CURVE, version=1, forms=None):
    forms = forms or {}
    parts = tlv(2, bytes([version])) + tlv(4, scalar, forms.get("scalar", 0))
    if curve is not None:
        parts += tlv(0xA0, curve, forms.get("a0", 0))
    if point is not None:
        parts += tlv(0xA1, tlv(3, b"\x00" + point, forms.get("bits", 0)), forms.get("a1", 0))
    return tlv(0x30, parts, forms.get("seq", 0))


def pkcs8_ec(inner, version=0, alg=P256_ALG, extra=b"", forms=None):
    forms = forms or {}
    body = tlv(2, bytes([version])) + tlv(0x30, alg, forms.get("alg", 0)) + tlv(4, inner, forms.get("oct", 0)) + extra
    return tlv(0x30, body, forms.get("outer", 0))


def spki(alg, key_bits, unused=0, forms=None):
    forms = forms or {}
    return tlv(0x30, tlv(0x30, alg) + tlv(3, bytes([unused]) + key_bits, forms.get("bits", 0)), forms.get("outer", 0))


ED_ALG = bytes([6, 3, 43, 101, 112])
X25519_ALG = bytes([6, 3, 43, 101, 110])
ED448_ALG = bytes([6, 3, 43, 101, 113])
SECP256K1 = bytes([6, 5, 43, 129, 4, 0, 10])
SECP384R1 = bytes([6, 5, 43, 129, 4, 0, 34])
EC_PUBLIC_KEY = bytes([6, 7, 42, 134, 72, 206, 61, 2, 1])
RSA_ALG = bytes([6, 9, 42, 134, 72, 134, 247, 13, 1, 1, 1, 5, 0])


def ed_pkcs8_v2(seed, pub):
    return tlv(0x30, tlv(2, b"\x01") + tlv(0x30, ED_ALG) + tlv(4, tlv(4, seed)) + tlv(0x81, b"\x00" + pub))


# ---------------------------------------------------------------------------------------
# Corpus
# ---------------------------------------------------------------------------------------


def rec(op, label, cap, data):
    return (op, label, cap, data)


def der_mutations(d, rng, count):
    out = []
    for i in range(len(d)):
        for v in (0, 255, d[i] ^ 1, (d[i] + 1) % 256, (d[i] - 1) % 256, d[i] ^ 0x80):
            out.append(d[:i] + bytes([v]) + d[i + 1:])
        out.append(d[:i] + d[i + 1:])
        out.append(d[:i] + bytes([rng.randrange(256)]) + d[i:])
    for n in range(len(d)):
        out.append(d[:n])
    for extra in (b"\x00", b"\x05\x00", b"\x30\x00", b"\xff" * 3):
        out.append(d + extra)
    for _ in range(count):
        x = bytearray(d)
        for _ in range(rng.randrange(1, 4)):
            x[rng.randrange(len(x))] = rng.randrange(256)
        out.append(bytes(x))
    return out


def pem_mutations(text, label, rng, count):
    lines = text.split(b"\n")
    body = b"".join(lines[1:-2])
    out = [
        text.replace(b"\n", b"\r\n"),
        text[:-1],
        text + b"\n",
        b" " + text,
        b"\n" + text,
        text + b"x",
        text.replace(b"-----BEGIN ", b"-----BEGIN  "),
        text.lower(),
        text.replace(label, label.lower()),
        text.replace(b"-----\n", b"-----\nProc-Type: 4,ENCRYPTED\n\n", 1),
        text.replace(b"-----END", b"\n-----END"),
        text.replace(b"-----END " + label, b"-----END X" + label),
        text + text,
        b"-----BEGIN " + label + b"-----\n" + wrap64(body)[:-1] + b" \n-----END " + label + b"-----\n",
        b"-----BEGIN " + label + b"-----\n" + body.rstrip(b"=") + b"\n-----END " + label + b"-----\n",
        b"-----BEGIN " + label + b"-----\n" + body + b"=\n-----END " + label + b"-----\n",
        b"-----BEGIN " + label + b"-----\n" + b"\n-----END " + label + b"-----\n",
        b"-----BEGIN " + label + b"-----\n" + body.replace(b"+", b"-").replace(b"/", b"_") + b"\n-----END " + label + b"-----\n",
    ]
    for width in (63, 65, 76, 16, 4):
        out.append(b"-----BEGIN " + label + b"-----\n"
                   + b"".join(body[i:i + width] + b"\n" for i in range(0, len(body), width))
                   + b"-----END " + label + b"-----\n")
    if len(body) > 64:
        out.append(b"-----BEGIN " + label + b"-----\n" + body + b"\n-----END " + label + b"-----\n")
    # Non-canonical final character: set unused bits.
    stripped = body.rstrip(b"=")
    padn = len(body) - len(stripped)
    if padn:
        alphabet = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
        last = alphabet.index(stripped[-1:])
        for bit in range(2 if padn == 1 else 4):
            v = last | (1 << bit)
            nb = stripped[:-1] + alphabet[v:v + 1] + b"=" * padn
            out.append(pem_text_raw(label, nb))
    for i in range(len(text)):
        if rng.random() < 0.25:
            for v in (b"\n", b"=", b" ", b"A", b"\r", b"-", b"\x00", b"\xc3"):
                out.append(text[:i] + v + text[i + 1:])
            out.append(text[:i] + text[i + 1:])
    for _ in range(count):
        x = bytearray(text)
        x[rng.randrange(len(x))] = rng.randrange(256)
        out.append(bytes(x))
    return out


def pem_text_raw(label, b64):
    return b"-----BEGIN " + label + b"-----\n" + wrap64(b64) + b"-----END " + label + b"-----\n"


def corpus(eds, ecs, rng, quick):
    recs = []
    caps = (0, 31, 32, 39, 64, 65, 70, 8192)
    k = 3 if quick else 12

    # Services' fixed test keys.
    svc_pub = b"-----BEGIN PUBLIC KEY-----\nMCowBQYDK2VwAyEAQehlFqappiwSQvk35Sw/AFSG5WCSLrNGilao0RB+5TY=\n-----END PUBLIC KEY-----\n"
    svc_priv = b"-----BEGIN PRIVATE KEY-----\nMC4CAQAwBQYDK2VwBCIEIBUC6/siDSRhvkA2B+nU2MeH6/ULZ6VmHRYKaC93i4Lk\n-----END PRIVATE KEY-----\n"
    svc_es256 = (b"-----BEGIN PUBLIC KEY-----\nMFkwEwYHKoZIzj0CAQYIKoZIzj0DAQcDQgAEbU1eQSV3K5E268E6zZriwuIsoT2P\n"
                 b"2oPSzYI6f1TZQb2ugroxVqcK2c/mPVsqdD6D+hbUNZMUnghwHs3j2O4NCQ==\n-----END PUBLIC KEY-----\n")
    for t in (svc_pub, svc_priv, svc_es256):
        for op in (OP_ED_PUB_PEM, OP_ED_PRIV_PEM, OP_P_PUB_PEM, OP_P_PRIV_PEM, OP_P_SEC1_PEM):
            recs.append(rec(op, b"", 8192, t))

    for e in eds:
        for cap in caps:
            recs.append(rec(OP_ED_PUB, b"", cap, e["pub_der"]))
            recs.append(rec(OP_ED_PRIV, b"", cap, e["priv_der"]))
            recs.append(rec(OP_ED_PUB_PEM, b"", cap, e["pub_pem"]))
            recs.append(rec(OP_ED_PRIV_PEM, b"", cap, e["priv_pem"]))
        v2 = ed_pkcs8_v2(e["seed"], e["pub"])
        recs.append(rec(OP_ED_PRIV, b"", 8192, v2))
        recs.append(rec(OP_ED_PRIV_PEM, b"", 8192, pem_text(b"PRIVATE KEY", v2)))
        recs.append(rec(OP_ENCODE, b"PUBLIC KEY", 8192, e["pub_der"]))
        recs.append(rec(OP_ENCODE, b"PRIVATE KEY", 8192, e["priv_der"]))
        for d in [e["pub_der"]] + der_mutations(e["pub_der"], rng, k):
            recs.append(rec(OP_ED_PUB, b"", 8192, d))
        for d in [e["priv_der"], v2] + der_mutations(e["priv_der"], rng, k) + der_mutations(v2, rng, k):
            recs.append(rec(OP_ED_PRIV, b"", 8192, d))
        for t in pem_mutations(e["pub_pem"], b"PUBLIC KEY", rng, k):
            recs.append(rec(OP_ED_PUB_PEM, b"", 8192, t))
            recs.append(rec(OP_DECODE, b"PUBLIC KEY", 8192, t))
        for t in pem_mutations(e["priv_pem"], b"PRIVATE KEY", rng, k):
            recs.append(rec(OP_ED_PRIV_PEM, b"", 8192, t))
            recs.append(rec(OP_DECODE, b"PRIVATE KEY", 8192, t))
        # Ed25519 lookalikes.
        for d in (spki(X25519_ALG, e["pub"]), spki(ED448_ALG, e["pub"]), spki(ED_ALG, e["pub"], unused=1),
                  tlv(0x30, tlv(0x30, ED_ALG + b"\x05\x00") + tlv(3, b"\x00" + e["pub"])),
                  spki(ED_ALG, e["pub"] + b"\x00"), spki(ED_ALG, e["pub"][:31]),
                  spki(ED_ALG, e["pub"], forms={"outer": 1}), spki(ED_ALG, e["pub"], forms={"bits": 1})):
            recs.append(rec(OP_ED_PUB, b"", 8192, d))
        for d in (e["priv_der"] + tlv(0xA0, b""), tlv(0x30, tlv(2, b"\x01") + tlv(0x30, ED_ALG) + tlv(4, tlv(4, e["seed"]))),
                  tlv(0x30, tlv(2, b"\x00") + tlv(0x30, ED_ALG) + tlv(4, tlv(4, e["seed"])) + tlv(0x81, b"\x00" + e["pub"])),
                  tlv(0x30, tlv(2, b"\x01") + tlv(0x30, ED_ALG) + tlv(4, tlv(4, e["seed"])) + tlv(0xA1, tlv(3, b"\x00" + e["pub"]))),
                  tlv(0x30, tlv(2, b"\x00") + tlv(0x30, X25519_ALG) + tlv(4, tlv(4, e["seed"])))):
            recs.append(rec(OP_ED_PRIV, b"", 8192, d))

    for e in ecs:
        for cap in caps:
            recs.append(rec(OP_P_PUB, b"", cap, e["pub_der"]))
            recs.append(rec(OP_P_PRIV, b"", cap, e["priv_der"]))
            recs.append(rec(OP_P_SEC1, b"", cap, e["sec1_der"]))
            recs.append(rec(OP_P_PUB_PEM, b"", cap, e["pub_pem"]))
            recs.append(rec(OP_P_PRIV_PEM, b"", cap, e["priv_pem"]))
            recs.append(rec(OP_P_SEC1_PEM, b"", cap, e["sec1_pem"]))
        recs.append(rec(OP_P_SEC1, b"", 8192, e["sec1_nopub_der"]))
        recs.append(rec(OP_P_SEC1_PEM, b"", 8192, e["sec1_nopub_pem"]))
        for label, key in ((b"PUBLIC KEY", "pub_der"), (b"PRIVATE KEY", "priv_der"), (b"EC PRIVATE KEY", "sec1_der")):
            recs.append(rec(OP_ENCODE, label, 8192, e[key]))
        s, p = e["scalar"], e["point"]
        variants_sec1 = [ec_private_key(s, p), ec_private_key(s, None), ec_private_key(s, p, curve=None),
                         ec_private_key(s, None, curve=None), ec_private_key(s, p, curve=SECP384R1),
                         ec_private_key(s, p, version=0), ec_private_key(s, p, version=2),
                         ec_private_key(s, b"\x02" + p[1:33]), ec_private_key(s, b"\x03" + p[1:33]),
                         ec_private_key(s, b"\x06" + p[1:]),
                         ec_private_key(s[1:], p), ec_private_key(b"\x00" + s, p),
                         ec_private_key(bytes(32), p), ec_private_key(N.to_bytes(32, "big"), p),
                         ec_private_key((N - 1).to_bytes(32, "big"), p), ec_private_key((N + 1).to_bytes(32, "big"), p),
                         ec_private_key((1).to_bytes(32, "big"), p),
                         ec_private_key(s, p, forms={"seq": 1}), ec_private_key(s, p, forms={"scalar": 1}),
                         ec_private_key(s, p, forms={"a0": 1}), ec_private_key(s, p, forms={"a1": 1}),
                         ec_private_key(s, p, forms={"bits": 1}), ec_private_key(s, p, forms={"seq": 2}),
                         ec_private_key(s, p) + b"\x00",
                         tlv(0x30, tlv(2, b"\x01") + tlv(4, s) + tlv(0xA1, tlv(3, b"\x00" + p)) + tlv(0xA0, P256_CURVE)),
                         tlv(0x30, tlv(2, b"\x01") + tlv(4, s) + tlv(0xA0, P256_CURVE) + tlv(0xA2, b"")),
                         tlv(0x30, tlv(2, b"\x01") + tlv(4, s) + tlv(0xA0, P256_CURVE + b"\x00")),
                         tlv(0x30, tlv(2, b"\x01") + tlv(4, s) + tlv(0xA1, tlv(3, b"\x00" + p) + b"\x00")),
                         tlv(0x30, tlv(2, b"\x01") + tlv(4, s) + tlv(0xA1, tlv(3, b"\x01" + p))),
                         tlv(0x30, tlv(2, b"\x00\x01") + tlv(4, s)),
                         tlv(0x30, tlv(5, b"\x01") + tlv(4, s))]
        for d in variants_sec1:
            recs.append(rec(OP_P_SEC1, b"", 8192, d))
            recs.append(rec(OP_P_SEC1_PEM, b"", 8192, pem_text(b"EC PRIVATE KEY", d)))
        inner = ec_private_key(s, p, curve=None)
        variants_p8 = [pkcs8_ec(inner), pkcs8_ec(ec_private_key(s, None, curve=None)), pkcs8_ec(ec_private_key(s, p)),
                       pkcs8_ec(inner, version=1), pkcs8_ec(inner, alg=EC_PUBLIC_KEY + SECP256K1),
                       pkcs8_ec(inner, alg=EC_PUBLIC_KEY + SECP384R1), pkcs8_ec(inner, alg=EC_PUBLIC_KEY),
                       pkcs8_ec(inner, alg=RSA_ALG), pkcs8_ec(inner, extra=tlv(0xA0, b"")),
                       pkcs8_ec(inner, extra=tlv(0x81, b"\x00" + p)), pkcs8_ec(inner, forms={"outer": 1}),
                       pkcs8_ec(inner, forms={"alg": 1}), pkcs8_ec(inner, forms={"oct": 1}),
                       pkcs8_ec(inner) + b"\x00", pkcs8_ec(inner + b"\x00"),
                       pkcs8_ec(ec_private_key(s, p, curve=SECP384R1)),
                       pkcs8_ec(ec_private_key(bytes(32), p, curve=None))]
        for d in variants_p8:
            recs.append(rec(OP_P_PRIV, b"", 8192, d))
            recs.append(rec(OP_P_PRIV_PEM, b"", 8192, pem_text(b"PRIVATE KEY", d)))
        for d in (spki(EC_PUBLIC_KEY + P256_CURVE, b"\x02" + p[1:33]), spki(EC_PUBLIC_KEY + SECP256K1, p),
                  spki(EC_PUBLIC_KEY + P256_CURVE, p, unused=1), spki(EC_PUBLIC_KEY + P256_CURVE, p, forms={"outer": 1}),
                  spki(EC_PUBLIC_KEY + P256_CURVE, b"\x06" + p[1:]), spki(EC_PUBLIC_KEY, p), e["pub_der"] + b"\x00"):
            recs.append(rec(OP_P_PUB, b"", 8192, d))
        for d in [e["pub_der"]] + der_mutations(e["pub_der"], rng, k):
            recs.append(rec(OP_P_PUB, b"", 8192, d))
        for d in [e["priv_der"]] + der_mutations(e["priv_der"], rng, k):
            recs.append(rec(OP_P_PRIV, b"", 8192, d))
        for d in [e["sec1_der"]] + der_mutations(e["sec1_der"], rng, k):
            recs.append(rec(OP_P_SEC1, b"", 8192, d))
        for t in pem_mutations(e["priv_pem"], b"PRIVATE KEY", rng, k):
            recs.append(rec(OP_P_PRIV_PEM, b"", 8192, t))
            recs.append(rec(OP_DECODE, b"PRIVATE KEY", 8192, t))
        for t in pem_mutations(e["sec1_pem"], b"EC PRIVATE KEY", rng, k):
            recs.append(rec(OP_P_SEC1_PEM, b"", 8192, t))
        for t in pem_mutations(e["pub_pem"], b"PUBLIC KEY", rng, k):
            recs.append(rec(OP_P_PUB_PEM, b"", 8192, t))

    # Envelope: random DER of every length class, labels, capacities.
    labels = [b"PUBLIC KEY", b"PRIVATE KEY", b"EC PRIVATE KEY", b"CERTIFICATE", b"X", b"A-B C", b"x" * 64]
    bad_labels = [b"", b" A", b"A ", b"A  B", b"A--B", b"A- B", b"-A", b"A-", b"x" * 65, b"A\tB", b"\xc3\xa9", b"A\x7fB"]
    lengths = list(range(1, 200)) + [255, 256, 257, 1000, 3000, 6000] + ([] if quick else list(range(200, 700, 7)))
    for n in lengths:
        der = bytes(rng.randrange(256) for _ in range(n))
        label = rng.choice(labels)
        t = pem_text(label, der)
        recs.append(rec(OP_ENCODE, label, 16384, der))
        recs.append(rec(OP_ENCODE, label, len(t) - 1, der))
        recs.append(rec(OP_ENCODE, label, len(t), der))
        recs.append(rec(OP_DECODE, label, 8192, t))
        recs.append(rec(OP_DECODE, label, n, t))
        recs.append(rec(OP_DECODE, label, n - 1, t))
        recs.append(rec(OP_DECODE, b"OTHER", 8192, t))
        if n < 150:
            for m in pem_mutations(t, label, rng, 2):
                recs.append(rec(OP_DECODE, label, 8192, m))
    for lab in bad_labels:
        recs.append(rec(OP_ENCODE, lab, 16384, b"\x30\x00"))
        recs.append(rec(OP_DECODE, lab, 8192, pem_text(lab, b"\x30\x00")))
    recs.append(rec(OP_ENCODE, b"X", 16384, b""))
    for l in list(range(0, 70)):
        for n in (0, 1, 2, 3, 4, 47, 48, 49, 50, 51, 96, 97, 4095, 65534):
            recs.append(rec(OP_LEN, b"", l, bytes(n)))

    # DER lengths.
    for _ in range(2000 if quick else 20000):
        n = rng.randrange(0, 12)
        recs.append(rec(OP_TLV, b"", 0, bytes(rng.choice((0, 1, 2, 4, 31, 48, 127, 128, 129, 130, 131, 132, 133, 255, rng.randrange(256))) for _ in range(n))))
    for content_len in (0, 1, 127, 128, 255, 256, 300):
        content = bytes(content_len)
        for form in (0, 1, 2):
            recs.append(rec(OP_TLV, b"", 0, tlv(4, content, form)))
        recs.append(rec(OP_TLV, b"", 0, tlv(4, content)[:-1] if content_len else b"\x04"))
        recs.append(rec(OP_TLV, b"", 0, tlv(4, content) + b"\x00"))
    for l in (b"\x84\x00\x00\x00\x80", b"\x84\x01\x00\x00\x00", b"\x85\x01\x00\x00\x00\x00", b"\x81\x7f", b"\x82\x00\x80", b"\x82\x01\x00"):
        recs.append(rec(OP_TLV, b"", 0, b"\x04" + l + bytes(300)))
    return recs


# ---------------------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------------------


def encode_records(recs):
    out = bytearray()
    for op, label, cap, data in recs:
        assert len(label) < 256 and cap < 65536 and len(data) < 65535
        out += bytes([op, len(label)]) + label + cap.to_bytes(2, "big") + len(data).to_bytes(2, "big") + data
    return bytes(out)


def run_binary(recs):
    p = subprocess.run([BINARY], input=encode_records(recs), capture_output=True)
    if p.returncode != 0:
        sys.exit("pem_vectors exited with %d: %s" % (p.returncode, p.stderr.decode(errors="replace")[:400]))
    lines = p.stdout.decode().split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    if len(lines) != len(recs):
        sys.exit("pem_vectors printed %d lines for %d records" % (len(lines), len(recs)))
    return lines


def independent_checks(eds, ecs):
    """The generated keys against openssl's own view, before any harness run."""
    problems = []
    for e in eds:
        if e["pub_der"] != ED_SPKI + e["pub"] or e["priv_der"] != ED_PKCS8 + e["seed"]:
            problems.append("openssl Ed25519 key layout differs from the RFC 8410 prefixes")
        if pem_text(b"PUBLIC KEY", e["pub_der"]) != e["pub_pem"] or pem_text(b"PRIVATE KEY", e["priv_der"]) != e["priv_pem"]:
            problems.append("openssl Ed25519 PEM differs from the 64-column profile")
        ok, dump = openssl_accepts(ed_pkcs8_v2(e["seed"], e["pub"]), True)
        f = text_fields(dump) if ok else {}
        if not ok or bytes.fromhex(f.get("priv", "")) != e["seed"] or bytes.fromhex(f.get("pub", "")) != e["pub"]:
            problems.append("openssl does not read the PKCS#8 v2 Ed25519 key built here")
    for e in ecs:
        if e["pub_der"] != P256_SPKI + e["point"][1:]:
            problems.append("openssl P-256 SPKI layout differs")
        for key, label in (("pub_der", b"PUBLIC KEY"), ("priv_der", b"PRIVATE KEY"), ("sec1_der", b"EC PRIVATE KEY")):
            if pem_text(label, e[key]) != e["%s_pem" % key[:-4]]:
                problems.append("openssl %s PEM differs from the 64-column profile" % label.decode())
        s, p = e["scalar"], e["point"]
        if e["sec1_der"] != ec_private_key(s, p) or e["sec1_nopub_der"] != ec_private_key(s, None):
            problems.append("openssl SEC1 layout differs from the one built here")
        if e["priv_der"] != pkcs8_ec(ec_private_key(s, p, curve=None)):
            problems.append("openssl PKCS#8 EC layout differs from the one built here")
        for d in (pkcs8_ec(ec_private_key(s, None, curve=None)), pkcs8_ec(ec_private_key(s, p))):
            ok, dump = openssl_accepts(d, True)
            if not ok or int(text_fields(dump).get("priv", "0"), 16) != int.from_bytes(s, "big"):
                problems.append("openssl refuses a PKCS#8 EC variant accepted here")
    return sorted(set(problems))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--seed", type=int, default=20261218)
    ap.add_argument("--keys", type=int, default=0)
    ap.add_argument("--show", type=int, default=10)
    args = ap.parse_args()
    if not os.path.exists(BINARY):
        sys.exit("build the harness first: $K --package conformance build")
    rng = random.Random(args.seed)
    count = args.keys or (4 if args.quick else 24)
    workdir = tempfile.mkdtemp(prefix="pemkeys-")
    try:
        eds, ecs = make_keys(count, workdir, rng)
        problems = independent_checks(eds, ecs)
    finally:
        shutil.rmtree(workdir, ignore_errors=True)
    shorts, tries = make_short_keys(3 if args.quick else 12, 1 if args.quick else 3, 1500 if args.quick else 6000, rng)
    short_problems, lenient = short_independent(shorts)
    problems = sorted(set(problems + short_problems))
    for p in problems:
        print("independent:", p)
    recs = corpus(eds, ecs, rng, args.quick)
    base = len(recs)
    srecs, schecks = short_corpus(shorts, rng, 2 if args.quick else 6)
    recs += srecs
    lines = run_binary(recs)
    short_bad = 0
    short_accepted = 0
    for i, cap, scalar, point, why in schecks:
        got = lines[base + i]
        short_accepted += got.startswith("O")
        if not short_check(got, cap, scalar, point):
            short_bad += 1
            if short_bad <= args.show:
                print("SHORT %s cap=%d: got %s, want %s" % (why, cap, got[:200], "refusal" if scalar is None else scalar.hex()))
    genpkey = sum(k["source"] == "genpkey" for k in shorts)
    print("short scalars: %d keys (%d from openssl genpkey with a zero top byte, found in %d keys; %d chosen with 1-10 "
          "leading zero bytes, points by openssl), %d records, %d checked against openssl / the p256 0.13 model "
          "(%d accepted), %d disagree; openssl also reads %d encodings that p256 0.13 refuses"
          % (len(shorts), genpkey, tries, len(shorts) - genpkey, len(srecs), len(schecks), short_accepted, short_bad, lenient))
    mismatches = 0
    accepted = 0
    oracle_disagree = 0
    for (op, label, cap, data), got in zip(recs, lines):
        want = reference(op, label, cap, data)
        if got.startswith("O") or (got.startswith("T") and got != "T -"):
            accepted += 1
        if op == OP_DECODE:
            strict = strict_accepts(data, label)
            ref_ok = want.startswith("O")
            if (strict is not None and len(strict) <= min(cap, 8192)) != ref_ok:
                oracle_disagree += 1
                if oracle_disagree <= args.show:
                    print("ORACLE", op, label, cap, data[:120], want)
        if got != want:
            mismatches += 1
            if mismatches <= args.show:
                print("MISMATCH op=%d label=%r cap=%d data=%s\n  got  %s\n  want %s" % (op, label, cap, data[:200].hex(), got[:300], want[:300]))
    # Key bytes against openssl's text dump, on the pristine keys.
    key_checks = 0
    for e in eds:
        r = ref_ed_priv(e["priv_der"], 40, 70)
        key_checks += 1
        if isinstance(r, int) or r[1] != e["seed"]:
            mismatches += 1
            print("Ed25519 seed differs from openssl")
    for e in ecs:
        r = ref_p_priv(e["priv_der"], 40, 70)
        key_checks += 1
        if isinstance(r, int) or r[1] != e["scalar"] or r[2] != e["point"]:
            mismatches += 1
            print("P-256 key differs from openssl")
    print("pem: %d records (%d accepted), %d keys from openssl, %d mismatches, %d strict-oracle disagreements, %d independent problems"
          % (len(recs), accepted, 2 * count + genpkey, mismatches, oracle_disagree, len(problems)))
    sys.exit(1 if mismatches or oracle_disagree or problems or short_bad else 0)


if __name__ == "__main__":
    main()
