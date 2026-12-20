"""Conformance run for the Makoto jsonwebtoken and totp packages.

Builds a corpus of several thousand records (mostly hostile tokens), works
out each expected line with the independent model in jwt_ref.py (and, for
TOTP, Python's hmac and hashlib), runs the native driver in this directory
over the corpus and compares line by line.

OpenSSL produces the signatures of every signed token (Ed25519, ECDSA P-256
with SHA-256, RSASSA-PKCS1-v1_5 SHA-256 at 2048, 3072 and 4096 bits) from
keys it generates for this run, and checks every signature the model
verifies or refuses, so the model's crypto verdicts are compared with
OpenSSL's as well as with the port's.

Nothing leaves the machine: keys and scratch files live under
conformance/target/corpus and are generated afresh on every run.

    python3.12 conformance/compare.py --kamotsu <path to kamotsu>
"""
import argparse
import base64
import hashlib
import hmac
import os
import random
import struct
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import jwt_ref as ref  # noqa: E402

OPENSSL = "/opt/homebrew/bin/openssl"
WORK = HERE / "target" / "corpus"
BINARY = HERE / "target" / "debug" / "jwt_vectors"
NOW = 1_800_000_000

FAM_HMAC, FAM_RSA, FAM_EC, FAM_ED = 1, 2, 3, 4
A = ref.ALG_CODE  # name -> code


# ------------------------------------------------------------- encoding
def fld(b: bytes) -> bytes:
    assert len(b) <= 65535
    return len(b).to_bytes(2, "big") + b


def num(n: int) -> bytes:
    return fld(n.to_bytes(8, "big"))


def b64e(b: bytes) -> bytes:
    return base64.urlsafe_b64encode(b).rstrip(b"=")


# ------------------------------------------------------------- OpenSSL
def run(args, data=b""):
    return subprocess.run(args, input=data, capture_output=True)


def der_len(n):
    if n < 128:
        return bytes([n])
    b = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return bytes([0x80 | len(b)]) + b


def der(tag, body):
    return bytes([tag]) + der_len(len(body)) + body


def der_int(v: int):
    b = v.to_bytes(max(1, (v.bit_length() + 8) // 8), "big")
    return der(0x02, b)


def spki_ed(key: bytes) -> bytes:
    return bytes.fromhex("302a300506032b6570032100") + key


def spki_ec(point: bytes) -> bytes:
    alg = der(0x30, bytes.fromhex("06072a8648ce3d020106082a8648ce3d030107"))
    return der(0x30, alg + der(0x03, b"\x00" + point))


def spki_rsa(n: bytes, e: bytes) -> bytes:
    alg = der(0x30, bytes.fromhex("06092a864886f70d0101010500"))
    rsa = der(0x30, der_int(int.from_bytes(n, "big")) + der_int(int.from_bytes(e, "big")))
    return der(0x30, alg + der(0x03, b"\x00" + rsa))


def ecdsa_der_to_raw(sig: bytes) -> bytes:
    assert sig[0] == 0x30
    i = 2 if sig[1] < 128 else 2 + (sig[1] & 0x7F)
    out = b""
    for _ in range(2):
        assert sig[i] == 0x02
        ln = sig[i + 1]
        v = int.from_bytes(sig[i + 2:i + 2 + ln], "big")
        out += v.to_bytes(32, "big")
        i += 2 + ln
    return out


def ecdsa_raw_to_der(sig: bytes) -> bytes:
    r, s = int.from_bytes(sig[:32], "big"), int.from_bytes(sig[32:], "big")
    return der(0x30, der_int(r) + der_int(s))


class Key:
    """A key OpenSSL generated: what `decode` gets (`fam`, `key`,
    `exponent`) and what signs (`pem`)."""

    def __init__(self, name, fam, pem, key, exponent=b"", secret=None):
        self.name, self.fam, self.pem, self.key, self.exponent = name, fam, pem, key, exponent
        self.secret = secret


SIGN_CACHE = {}
SIGN_CALLS = [0]


def ossl_sign(k: Key, alg: str, msg: bytes) -> bytes:
    ck = (k.name, alg, msg)
    if ck in SIGN_CACHE:
        return SIGN_CACHE[ck]
    SIGN_CALLS[0] += 1
    if alg == "EdDSA":
        mf = WORK / "s.msg"
        mf.write_bytes(msg)
        r = run([OPENSSL, "pkeyutl", "-sign", "-inkey", k.pem, "-rawin", "-in", str(mf)])
        sig = r.stdout
    elif alg == "ES256":
        r = run([OPENSSL, "dgst", "-sha256", "-sign", k.pem], msg)
        sig = ecdsa_der_to_raw(r.stdout)
    elif alg == "RS256":
        r = run([OPENSSL, "dgst", "-sha256", "-sign", k.pem], msg)
        sig = r.stdout
    else:
        raise ValueError(alg)
    assert r.returncode == 0, r.stderr
    SIGN_CACHE[ck] = sig
    return sig


VERIFY_CACHE = {}


def ossl_verify(alg: int, key: bytes, exponent: bytes, msg: bytes, sig: bytes):
    """OpenSSL's verdict on a signature, or None when OpenSSL cannot load
    the key at all."""
    ck = (alg, key, exponent, msg, sig)
    if ck in VERIFY_CACHE:
        return VERIFY_CACHE[ck]
    pub = WORK / "v.pub.der"
    sf = WORK / "v.sig"
    if alg == A["EdDSA"]:
        if len(key) != 32:
            return None
        pub.write_bytes(spki_ed(key))
        sf.write_bytes(sig)
        mf = WORK / "v.msg"
        mf.write_bytes(msg)
        r = run([OPENSSL, "pkeyutl", "-verify", "-pubin", "-inkey", str(pub), "-keyform", "DER", "-rawin",
                 "-in", str(mf), "-sigfile", str(sf)])
    elif alg == A["ES256"]:
        if len(sig) != 64:
            verdict = False
            VERIFY_CACHE[ck] = verdict
            return verdict
        pub.write_bytes(spki_ec(key))
        sf.write_bytes(ecdsa_raw_to_der(sig))
        mf = WORK / "v.msg"
        mf.write_bytes(msg)
        r = run([OPENSSL, "pkeyutl", "-verify", "-pubin", "-inkey", str(pub), "-keyform", "DER", "-rawin",
                 "-digest", "sha256", "-in", str(mf), "-sigfile", str(sf)])
    else:
        # Not `openssl dgst -verify`: it reads at most the key's size of the
        # signature file and so accepts a signature with trailing bytes.
        pub.write_bytes(spki_rsa(key, exponent))
        sf.write_bytes(sig)
        mf = WORK / "v.msg"
        mf.write_bytes(msg)
        r = run([OPENSSL, "pkeyutl", "-verify", "-pubin", "-inkey", str(pub), "-keyform", "DER", "-rawin",
                 "-digest", "sha256", "-in", str(mf), "-sigfile", str(sf)])
    out = r.stdout + r.stderr
    if b"Verified OK" in out or b"Signature Verified Successfully" in out:
        verdict = True
    elif b"Could not read" in out or b"Could not find" in out or b"unable to load" in out.lower():
        verdict = None
    else:
        verdict = False
    VERIFY_CACHE[ck] = verdict
    return verdict


def text_fields(pem: str):
    out = run([OPENSSL, "pkey", "-in", pem, "-text", "-noout"]).stdout.decode()
    fields, cur = {}, None
    for line in out.splitlines():
        if not line.startswith(" ") and ":" in line:
            name, _, rest = line.partition(":")
            cur = name.strip()
            fields[cur] = rest.strip()
        elif cur is not None:
            fields[cur] += line.strip()
    return fields


def hexfield(v: str) -> bytes:
    return bytes.fromhex(v.replace(":", "").split("(")[0].strip())


def make_keys():
    keys = {}
    for i in (1, 2):
        pem = str(WORK / f"ed{i}.pem")
        run([OPENSSL, "genpkey", "-algorithm", "ed25519", "-out", pem])
        der_priv = run([OPENSSL, "pkey", "-in", pem, "-outform", "DER"]).stdout
        der_pub = run([OPENSSL, "pkey", "-in", pem, "-pubout", "-outform", "DER"]).stdout
        seed, pub = der_priv[-32:], der_pub[-32:]
        assert ref.ed_public(seed) == pub, "Ed25519 public key disagrees with OpenSSL"
        run([OPENSSL, "pkey", "-in", pem, "-pubout", "-out", str(WORK / f"ed{i}.pub.pem")])
        keys[f"ed{i}"] = Key(f"ed{i}", FAM_ED, pem, pub, secret=seed)
    for i in (1, 2):
        pem = str(WORK / f"ec{i}.pem")
        run([OPENSSL, "genpkey", "-algorithm", "EC", "-pkeyopt", "ec_paramgen_curve:P-256", "-out", pem])
        f = text_fields(pem)
        d = int.from_bytes(hexfield(f["priv"]), "big")
        point = hexfield(f["pub"])
        assert ref.p256_public(d) == point, "P-256 public key disagrees with OpenSSL"
        keys[f"ec{i}"] = Key(f"ec{i}", FAM_EC, pem, point, secret=d.to_bytes(32, "big"))
    for bits in (2048, 3072, 4096):
        pem = str(WORK / f"rsa{bits}.pem")
        run([OPENSSL, "genpkey", "-algorithm", "RSA", "-pkeyopt", f"rsa_keygen_bits:{bits}", "-out", pem])
        f = text_fields(pem)
        n = hexfield(f["modulus"]).lstrip(b"\x00")
        e = int(f["publicExponent"].split()[0])
        d = int.from_bytes(hexfield(f["privateExponent"]), "big")
        keys[f"rsa{bits}"] = Key(f"rsa{bits}", FAM_RSA, pem, n, e.to_bytes(3, "big"), secret=d)
    return keys


# ------------------------------------------------------------- settings
class V:
    """Validation settings for both the driver and the model."""

    def __init__(self, required=("exp",), leeway=60, reject=0, validate_exp=True, validate_nbf=False,
                 validate_aud=True, iss=None, aud=None, sub=None):
        self.required, self.leeway, self.reject = tuple(required), leeway, reject
        self.validate_exp, self.validate_nbf, self.validate_aud = validate_exp, validate_nbf, validate_aud
        self.iss, self.aud, self.sub = iss, aud, sub

    def wire(self) -> bytes:
        r = set(self.required)
        flags = bytes([
            "exp" in r, "nbf" in r, "sub" in r, "iss" in r, "aud" in r,
            self.validate_exp, self.validate_nbf, self.validate_aud,
            self.iss is not None, self.aud is not None, self.sub is not None,
        ])
        iss = "\0".join(self.iss or []).encode()
        aud = "\0".join(self.aud or []).encode()
        sub = (self.sub or "").encode()
        return fld(flags) + num(self.leeway) + num(self.reject) + fld(iss) + fld(aud) + fld(sub)

    def model(self):
        return ref.Validation(required=self.required, leeway=self.leeway, reject=self.reject,
                              validate_exp=self.validate_exp, validate_nbf=self.validate_nbf,
                              validate_aud=self.validate_aud, iss=self.iss, aud=self.aud, sub=self.sub)


DEFAULT = V()


# ------------------------------------------------------------- corpus
class Corpus:
    def __init__(self):
        self.records = []  # (category, wire bytes, expected line)
        self.xcheck = {"agree": 0, "disagree": [], "skipped": 0, "known": []}

    def add(self, cat, wire, expected):
        self.records.append((cat, wire, expected))

    # decode ------------------------------------------------------------
    def decode(self, cat, token, k: Key, allowed, v=DEFAULT, now=NOW, key=None, exponent=None, fam=None):
        key = k.key if key is None else key
        exponent = k.exponent if exponent is None else exponent
        fam = k.fam if fam is None else fam
        allowed_codes = [A[a] if isinstance(a, str) else a for a in allowed]
        trace = {}
        err, alg = ref.decode(token, fam, key, exponent, allowed_codes, v.model(), now, strict=True, trace=trace)
        if err == ref.OK:
            view = trace["view"]
            line = f"0 {alg} {allowed_codes.index(alg)} {view['exp'][0]} {view['nbf'][0]} {view['aud'][0]}"
        else:
            line = f"E {err}"
        if "sig" in trace:
            self.cross_check(cat, trace["sig"], key, exponent)
        wire = (bytes([1]) + fld(token) + fld(bytes([fam])) + fld(key) + fld(exponent) + fld(bytes(allowed_codes))
                + v.wire() + num(now))
        self.add(cat, wire, line)

    def cross_check(self, cat, sig_step, key, exponent):
        alg, msg, sig, good = sig_step
        if alg == A["EdDSA"]:
            # OpenSSL against AWS-LC's rule (the port is stricter on small orders).
            good = ref.ed_verify(key, msg, sig, strict=False)
        verdict = ossl_verify(alg, key, exponent, msg, sig)
        if verdict is None:
            self.xcheck["skipped"] += 1
            return
        if alg == A["RS256"] and not ref.rsa_key_ok(key, exponent):
            self.xcheck["skipped"] += 1
            return
        if verdict == good:
            self.xcheck["agree"] += 1
        elif alg == A["ES256"] and len(key) == 65 and key[0] in (6, 7) and verdict and (key[64] & 1) == (key[0] & 1):
            # SEC1 "hybrid" points: OpenSSL and AWS-LC accept 0x06/0x07 with
            # a consistent parity bit; the port (p256::sec1_shape) refuses
            # them. The services never hand one over: their only EC decoding
            # key is `from_ec_components`, always 0x04 (NOTES.md).
            self.xcheck["known"].append((cat, "hybrid SEC1 point accepted by OpenSSL, refused by the port"))
        else:
            self.xcheck["disagree"].append((cat, alg, key.hex()[:16], sig.hex()[:32], good, verdict))

    def claims(self, cat, payload: bytes, v=DEFAULT, now=NOW):
        try:
            root = ref.json_parse(payload)
            view = ref.claims_view(root)
            code = ref.JSON if view is None else ref.validate(view, v.model(), now)
        except ref.JsonError:
            code = ref.JSON
        self.add(cat, bytes([2]) + fld(payload) + v.wire() + num(now), str(code))

    def header(self, cat, token):
        last = token.rfind(b".")
        prev = token.rfind(b".", 0, last) if last >= 0 else -1
        if last < 0 or prev < 0:
            line = f"E {ref.INVALID_TOKEN}"
        else:
            hb = ref.b64d(token[:prev])
            if hb is None:
                line = f"E {ref.BASE64}"
            else:
                err, alg, seen = ref.parse_header(hb)
                if err:
                    line = f"E {err}"
                else:
                    parts = [f"0 {alg}"]
                    for name in ("typ", "kid"):
                        node = seen.get(name)
                        if node is None or ref.is_null(node):
                            parts.append("-")
                        else:
                            parts.append(raw_token(hb, name).hex())
                    line = " ".join(parts)
        self.add(cat, bytes([10]) + fld(token), line)


def raw_token(doc: bytes, name: str) -> bytes:
    """The raw JSON string token of member `name` in a flat header object
    (the corpus only asks this of headers it wrote, with plain keys)."""
    key = b'"' + name.encode() + b'"'
    i = doc.index(key) + len(key)
    while doc[i:i + 1] in b" \t\r\n:":
        i += 1
    j = i + 1
    while doc[j:j + 1] != b'"':
        j += 2 if doc[j:j + 1] == b"\\" else 1
    return doc[i:j + 1]


def jtok(header: bytes, payload: bytes, k: Key, alg: str, sig=None) -> bytes:
    si = b64e(header) + b"." + b64e(payload)
    if sig is None:
        sig = ossl_sign(k, alg, si)
    return si + b"." + b64e(sig)


def hdr(alg: str, extra: str = "") -> bytes:
    return ('{"typ":"JWT","alg":"' + alg + '"' + extra + "}").encode()


def claims_json(**kw) -> bytes:
    parts = []
    for k, v in kw.items():
        parts.append('"' + k + '":' + v)
    return ("{" + ",".join(parts) + "}").encode()


GOOD = claims_json(sub='"user-1"', exp=str(NOW + 600), iat=str(NOW))
ALG_OF = {FAM_ED: "EdDSA", FAM_EC: "ES256", FAM_RSA: "RS256"}


def build(c: Corpus, keys, rng: random.Random):
    ks = list(keys.values())
    signing = [keys["ed1"], keys["ec1"], keys["rsa2048"], keys["rsa3072"], keys["rsa4096"]]

    # A. valid tokens and claim outcomes, every key
    claim_cases = [
        ("good", GOOD, DEFAULT),
        ("no exp", claims_json(sub='"u"'), DEFAULT),
        ("expired", claims_json(exp=str(NOW - 61)), DEFAULT),
        ("expired at leeway", claims_json(exp=str(NOW - 60)), DEFAULT),
        ("exp float", claims_json(exp="1.8e9"), DEFAULT),
        ("exp string", claims_json(exp='"1800000600"'), DEFAULT),
        ("exp negative", claims_json(exp="-1"), DEFAULT),
        ("exp -0", claims_json(exp="-0"), DEFAULT),
        ("exp u64 max", claims_json(exp="18446744073709551615"), DEFAULT),
        ("exp 2^64", claims_json(exp="18446744073709551616"), DEFAULT),
        ("exp empty array", claims_json(exp="[]"), DEFAULT),
        ("exp array", claims_json(exp="[1]"), DEFAULT),
        ("exp object", claims_json(exp='{"a":1}'), DEFAULT),
        ("exp null", claims_json(exp="null"), DEFAULT),
        ("nbf future", claims_json(exp=str(NOW + 600), nbf=str(NOW + 61)), V(validate_nbf=True)),
        ("nbf at leeway", claims_json(exp=str(NOW + 600), nbf=str(NOW + 60)), V(validate_nbf=True)),
        ("nbf ignored", claims_json(exp=str(NOW + 600), nbf=str(NOW + 6000)), DEFAULT),
        ("aud unexpected", claims_json(exp=str(NOW + 600), aud='"svc"'), DEFAULT),
        ("aud match", claims_json(exp=str(NOW + 600), aud='["x","svc"]'), V(aud=["svc"])),
        ("aud miss", claims_json(exp=str(NOW + 600), aud='["x"]'), V(aud=["svc"])),
        ("aud number passes", claims_json(exp=str(NOW + 600), aud="7"), V(aud=["svc"])),
        ("iss match", claims_json(exp=str(NOW + 600), iss='"niue"'), V(iss=["niue", "other"])),
        ("iss miss", claims_json(exp=str(NOW + 600), iss='"evil"'), V(iss=["niue"])),
        ("iss object passes", claims_json(exp=str(NOW + 600), iss='{"a":"niue"}'), V(iss=["niue"])),
        ("iss required failed", claims_json(exp=str(NOW + 600), iss="5"), V(required=("exp", "iss"), iss=["niue"])),
        ("sub miss", claims_json(exp=str(NOW + 600), sub='"b"'), V(sub="a")),
        ("sub array json", claims_json(exp=str(NOW + 600), sub='["a"]'), DEFAULT),
        ("sequence form", b'[' + str(NOW + 600).encode() + b',null,"s",null,null]', DEFAULT),
        ("sequence 4", b'[' + str(NOW + 600).encode() + b',null,"s",null]', DEFAULT),
        ("not object", b'"claims"', DEFAULT),
        ("duplicate exp", b'{"exp":' + str(NOW + 600).encode() + b',"exp":1}', DEFAULT),
        ("reject window", claims_json(exp=str(NOW + 30)), V(reject=100)),
        ("reject only nbf", claims_json(exp=str(NOW + 30), nbf=str(NOW)), V(reject=100, validate_exp=False, validate_nbf=True)),
        ("vault shape", claims_json(sub='"op"', exp=str(NOW + 300), iss='["kyc"]', aud='{"x":1}'),
         V(leeway=30, iss=["kyc"], aud=["vault"])),
    ]
    for k in ks:
        alg = ALG_OF[k.fam]
        for name, payload, v in claim_cases:
            signer = k
            if k.name in ("ed2", "ec2"):
                signer = k
            c.decode(f"A {name}", jtok(hdr(alg), payload, signer, alg), k, [alg], v)
    # wrong key of the same family
    c.decode("A wrong key", jtok(hdr("EdDSA"), GOOD, keys["ed2"], "EdDSA"), keys["ed1"], ["EdDSA"])
    c.decode("A wrong key", jtok(hdr("ES256"), GOOD, keys["ec2"], "ES256"), keys["ec1"], ["ES256"])
    c.decode("A wrong key", jtok(hdr("RS256"), GOOD, keys["rsa3072"], "RS256"), keys["rsa2048"], ["RS256"])
    c.decode("A wrong key", jtok(hdr("RS256"), GOOD, keys["rsa2048"], "RS256"), keys["rsa4096"], ["RS256"])

    # B. algorithm attacks
    alg_headers = [
        '{"alg":"none"}', '{"alg":"None"}', '{"alg":"NONE"}', '{"alg":""}', '{"alg":"eddsa"}',
        '{"alg":"HS256"}', '{"alg":"HS384"}', '{"alg":"HS512"}', '{"alg":"ES384"}', '{"alg":"RS384"}',
        '{"alg":"RS512"}', '{"alg":"PS256"}', '{"alg":"PS384"}', '{"alg":"PS512"}', '{"alg":"EdDSA"}',
        '{"alg":"ES256"}', '{"alg":"RS256"}', '{"alg":{"EdDSA":null}}', '{"alg":{"ES256":null}}',
        '{"alg":{"RS256":{}}}', '{"alg":["EdDSA"]}', '{"alg":12}', '{"alg":null}', '{"typ":"JWT"}',
        '{"alg":"ES256K"}', '{"alg":"Ed25519"}', '{"alg":"RS256 "}', '{"alg":"\\u0045dDSA"}',
    ]
    allowed_sets = [
        ["EdDSA"], ["ES256"], ["RS256"], ["HS256"], ["RS256", "RS384"], ["EdDSA", "ES256"], [],
        ["ES256", "ES384"], ["RS256", "PS256"], ["EdDSA", "EdDSA"], ["HS256", "HS384", "HS512"],
    ]
    for k in signing:
        alg = ALG_OF[k.fam]
        for h in alg_headers:
            token = jtok(h.encode(), GOOD, k, alg)
            for allowed in allowed_sets:
                c.decode("B alg", token, k, allowed)
        # unsigned and empty signatures
        for h in ('{"alg":"none"}', hdr(alg).decode()):
            si = b64e(h.encode()) + b"." + b64e(GOOD)
            c.decode("B unsigned", si + b".", k, [alg])
            c.decode("B unsigned", si, k, [alg])
    # confusion: an HMAC tag keyed with the public key, claimed under every family
    for k in signing:
        for hs in ("HS256", "HS384", "HS512"):
            si = b64e(hdr(hs)) + b"." + b64e(GOOD)
            dig = {"HS256": hashlib.sha256, "HS384": hashlib.sha384, "HS512": hashlib.sha512}[hs]
            tag = hmac.new(k.key, si, dig).digest()
            token = si + b"." + b64e(tag)
            c.decode("B confusion", token, k, [hs])
            c.decode("B confusion", token, k, [hs], fam=FAM_HMAC)
            c.decode("B confusion", token, k, [ALG_OF[k.fam]])
    # cross-family key with a valid token
    for k in signing:
        alg = ALG_OF[k.fam]
        token = jtok(hdr(alg), GOOD, k, alg)
        for other in signing:
            if other.fam != k.fam:
                c.decode("B family", token, other, [alg])
                c.decode("B family", token, other, [alg, ALG_OF[other.fam]])

    # C. truncation at every length
    for k in (keys["ed1"], keys["ec1"], keys["rsa2048"]):
        alg = ALG_OF[k.fam]
        token = jtok(hdr(alg, ',"kid":"k1"'), GOOD, k, alg)
        for n in range(len(token) + 1):
            c.decode("C truncated", token[:n], k, [alg])
        for n in range(1, len(token)):
            if rng.random() < 0.25:
                c.decode("C cut out", token[:n] + token[n + 1:], k, [alg])

    # D. segment mutations
    alphabet = ref.B64URL
    for k in (keys["ed1"], keys["ec1"], keys["rsa2048"]):
        alg = ALG_OF[k.fam]
        token = jtok(hdr(alg), GOOD, k, alg)
        segs = token.split(b".")
        for si in range(3):
            for suffix in (b"=", b"==", b"===", b"A", b"AA", b"AAA", b" ", b"\n", b"\x00", b"+", b"/", b"%3D"):
                s2 = list(segs)
                s2[si] = s2[si] + suffix
                c.decode("D suffix", b".".join(s2), k, [alg])
            for ch in alphabet:
                s2 = list(segs)
                s2[si] = s2[si][:-1] + bytes([ch])
                c.decode("D last char", b".".join(s2), k, [alg])
            for ch in b"+/=.~!\xff":
                s2 = list(segs)
                pos = rng.randrange(len(s2[si]))
                s2[si] = s2[si][:pos] + bytes([ch]) + s2[si][pos + 1:]
                c.decode("D bad char", b".".join(s2), k, [alg])
            s2 = list(segs)
            s2[si] = base64.b64encode(base64.urlsafe_b64decode(s2[si] + b"=" * (-len(s2[si]) % 4)))
            c.decode("D padded std", b".".join(s2), k, [alg])
        for extra in (b".", b"..", b"..."):
            c.decode("D dots", token + extra, k, [alg])
            c.decode("D dots", extra + token, k, [alg])
            c.decode("D dots", segs[0] + extra + segs[1] + b"." + segs[2], k, [alg])

    # E. header documents, signed
    header_docs = [
        '{"alg":"%s","alg":"%s"}', '{"alg":"%s","typ":"JWT","typ":"JWT"}', '{"alg":"%s","kid":"a","kid":"b"}',
        '{"alg":"%s","x":"1","x":"2"}', '{"alg":"%s","x":1}', '{"alg":"%s","x":null}', '{"alg":"%s","typ":7}',
        '{"alg":"%s","typ":null}', '{"alg":"%s","kid":null}', '{"alg":"%s","kid":"\\u006b1"}',
        '{"alg":"%s","x5c":"a"}', '{"alg":"%s","x5c":["a","b"]}', '{"alg":"%s","x5c":[1]}', '{"alg":"%s","crit":["exp"]}',
        '{"alg":"%s","crit":[]}', '{"alg":"%s","jwk":{"kty":"EC","crv":"P-256","x":"a","y":"b"}}',
        '{"alg":"%s","jwk":{"kty":"EC","crv":"P-999","x":"a","y":"b"}}', '{"alg":"%s","jwk":{"kty":"OKP","crv":"Ed25519","x":"a"}}',
        '{"alg":"%s","jwk":{"kty":"oct","k":"a"}}', '{"alg":"%s","jwk":{"kty":"RSA","n":"a"}}', '{"alg":"%s","jwk":7}',
        '{"alg":"%s","jwk":{"kty":"RSA","n":"a","e":"AQAB","use":"sig","alg":"RS256"}}',
        '{"alg":"%s","jwk":{"kty":"RSA","n":"a","e":"AQAB","alg":{"RS256":null}}}',
        '{"\\u0061lg":"%s"}', ' {"alg":"%s"} ', '{"alg":"%s"}x', '{"alg":"%s",}', '["%s"]', '{"alg":"%s","nested":{"a":"b"}}',
        '{"alg":"%s","cty":"JWT","jku":"u","x5u":"u","x5t":"t","x5t#S256":"t","enc":"e","zip":"z","url":"u","nonce":"n"}',
        '{"alg":"%s","enc":5}', '{"alg":"%s","s":"\\ud800"}', '{"alg":"%s","s":"\\udc00\\ud800"}', '{"alg":"%s","s":"\\ud83d\\ude00"}',
        '{"alg":"%s","s":"tab\there"}', '{"alg":"%s","s":"\\x"}', '{"alg":"%s"}\n', '\ufeff{"alg":"%s"}',
    ]
    for k in signing[:3]:
        alg = ALG_OF[k.fam]
        for doc in header_docs:
            d = doc.replace("%s", alg).encode("utf-8")
            token = jtok(d, GOOD, k, alg)
            c.decode("E header", token, k, [alg])
            c.header("E header", token)
        for raw in (b'{"alg":"' + alg.encode() + b'","s":"\xff"}', b'{"alg":"' + alg.encode() + b'","s":"\xc0\xaf"}',
                    b'{"alg":"' + alg.encode() + b'","s":"\xed\xa0\x80"}'):
            token = jtok(raw, GOOD, k, alg)
            c.decode("E header bytes", token, k, [alg])
            c.header("E header bytes", token)
        deep = ('{"alg":"' + alg + '","d":' + "[" * 126 + "]" * 126 + "}").encode()
        c.decode("E header depth", jtok(deep, GOOD, k, alg), k, [alg])
        deeper = ('{"alg":"' + alg + '","d":' + "[" * 127 + "]" * 127 + "}").encode()
        c.decode("E header depth", jtok(deeper, GOOD, k, alg), k, [alg])

    # F. signature mutations
    ed = keys["ed1"]
    token = jtok(hdr("EdDSA"), GOOD, ed, "EdDSA")
    si, _, sb = token.rpartition(b".")
    sig = base64.urlsafe_b64decode(sb + b"==")
    for i in range(64):
        for bit in (0, 7):
            s2 = bytearray(sig)
            s2[i] ^= 1 << bit
            c.decode("F ed bit", si + b"." + b64e(bytes(s2)), ed, ["EdDSA"])
    s_int = int.from_bytes(sig[32:], "little")
    for name, s_new in (("S+L", s_int + ref.L), ("S=L", ref.L), ("S=0", 0), ("S+2L", s_int + 2 * ref.L)):
        if s_new < 2 ** 256:
            c.decode(f"F ed {name}", si + b"." + b64e(sig[:32] + s_new.to_bytes(32, "little")), ed, ["EdDSA"])
    for bad in (b"", sig[:63], sig + b"\x00", bytes(64), b"\xff" * 64, sig[32:] + sig[:32], sig * 2, bytes(600)):
        c.decode("F ed length", si + b"." + b64e(bad), ed, ["EdDSA"])
    # non-canonical R: the canonical R with y + p when y < 19 is not reachable, so flip only the sign bit
    r_flip = bytearray(sig)
    r_flip[31] ^= 0x80
    c.decode("F ed R sign", si + b"." + b64e(bytes(r_flip)), ed, ["EdDSA"])
    # Ed25519 keys: non-canonical encodings and small orders
    P = ref.P
    for yv, sign in ((P, 0), (P + 1, 0), (2 ** 255 - 1, 0), (P - 1, 0), (1, 0), (1, 1), (0, 0), (P + 1, 1)):
        kb = (yv | (sign << 255)).to_bytes(32, "little")
        c.decode("F ed key", token, ed, ["EdDSA"], key=kb)
    # identity key (small order): sB = R gives a signature AWS-LC accepts
    ident = (1).to_bytes(32, "little")
    for msg_payload in (GOOD, claims_json(exp=str(NOW + 900))):
        si2 = b64e(hdr("EdDSA")) + b"." + b64e(msg_payload)
        s = rng.randrange(1, ref.L)
        R = ref._ed_enc(ref._ed_mul(s, ref.G))
        forged = R + s.to_bytes(32, "little")
        c.decode("F ed small-order key", si2 + b"." + b64e(forged), ed, ["EdDSA"], key=ident)
    ec = keys["ec1"]
    token = jtok(hdr("ES256"), GOOD, ec, "ES256")
    si, _, sb = token.rpartition(b".")
    sig = base64.urlsafe_b64decode(sb + b"=" * (-len(sb) % 4))
    for i in range(64):
        s2 = bytearray(sig)
        s2[i] ^= 0x01 << (i % 8)
        c.decode("F ec byte", si + b"." + b64e(bytes(s2)), ec, ["ES256"])
    r, s = int.from_bytes(sig[:32], "big"), int.from_bytes(sig[32:], "big")
    N = ref.PN
    variants = {
        "high S": (r, N - s), "r=0": (0, s), "s=0": (r, 0), "r=n": (N, s), "s=n": (r, N), "r+n": (r + N, s),
        "s+n": (r, s + N), "r,s swapped": (s, r),
    }
    for name, (rv, sv) in variants.items():
        if rv < 2 ** 256 and sv < 2 ** 256:
            c.decode(f"F ec {name}", si + b"." + b64e(rv.to_bytes(32, "big") + sv.to_bytes(32, "big")), ec, ["ES256"])
    for bad in (b"", sig[:63], sig + b"\x00", bytes(64), ecdsa_raw_to_der(sig), b"\x00" + sig[:63]):
        c.decode("F ec length", si + b"." + b64e(bad), ec, ["ES256"])
    # EC public keys: compressed, off-curve, infinity, wrong prefix
    point = ec.key
    comp = bytes([2 + (point[64] & 1)]) + point[1:33]
    for name, kb in (("compressed", comp), ("off curve", point[:64] + bytes([point[64] ^ 1])), ("prefix 6", b"\x06" + point[1:]),
                     ("infinity", b"\x00"), ("short", point[:64]), ("x only", point[1:33])):
        c.decode(f"F ec key {name}", token, ec, ["ES256"], key=kb)
    for k in (keys["rsa2048"], keys["rsa3072"], keys["rsa4096"]):
        token = jtok(hdr("RS256"), GOOD, k, "RS256")
        si, _, sb = token.rpartition(b".")
        sig = base64.urlsafe_b64decode(sb + b"=" * (-len(sb) % 4))
        for i in rng.sample(range(len(sig)), 24) + [0, len(sig) - 1]:
            s2 = bytearray(sig)
            s2[i] ^= 0x40
            c.decode("F rsa byte", si + b"." + b64e(bytes(s2)), k, ["RS256"])
        n_int = int.from_bytes(k.key, "big")
        for name, bad in (("sig=n", k.key), ("sig=n-1", (n_int - 1).to_bytes(len(k.key), "big")),
                          ("leading zero", b"\x00" + sig), ("stripped", sig[1:] if sig[0] == 0 else sig[:-1]),
                          ("empty", b""), ("zero", bytes(len(sig))), ("one", (1).to_bytes(len(sig), "big"))):
            c.decode(f"F rsa {name}", si + b"." + b64e(bad), k, ["RS256"])
        # key components: exponent forms, padded modulus
        for name, n2, e2 in (("e=3", k.key, b"\x03"), ("e=1", k.key, b"\x01"), ("e even", k.key, b"\x01\x00\x00"),
                             ("e padded", k.key, b"\x00" + k.exponent), ("n padded", b"\x00" + k.key, k.exponent),
                             ("e empty", k.key, b""), ("e 5 bytes", k.key, b"\x01\x00\x00\x00\x01")):
            c.decode(f"F rsa key {name}", token, k, ["RS256"], key=n2, exponent=e2)

    # G. claims through decode, one signer, and the claims op over a grid
    payloads = [p for _, p, _ in claim_cases] + [
        b'{}', b'[]', b'null', b'{"exp":1e400}', b'{"exp":0}', b'{"exp":00}', b'{"exp":1.0}', b'{"exp":true}',
        b'{"nbf":"1"}', b'{"nbf":[]}', b'{"nbf":[1]}', b'{"sub":5}', b'{"sub":null}', b'{"sub":{}}',
        b'{"aud":[]}', b'{"aud":[1,"a"]}', b'{"aud":["a",["b"]]}', b'{"iss":[]}', b'{"iss":true}',
        b'{"\\u0065xp":1800000600}', b'{"exp":1800000600,"EXP":1}', b'{"exp":1800000600,"x":{"exp":1}}',
        b'[1800000600,1800000000,"s","i",["a"]]', b'[1800000600,1800000000,"s","i",["a"],6]',
        b'[1800000600,[],"s","i","a"]', b'[1800000600,[1],"s","i","a"]', b'[[],null,null,null,null]',
        b'{"exp":1800000600,"s":"\\ud800"}', b'{"exp":1800000600}garbage', b' {"exp":1800000600} ',
        b'{"exp":18000006000000000000000}', b'{"exp":-1800000600}', b'{"exp":1800000600,"exp":1800000600}',
        b'{"nbf":1800000061,"exp":1800000600}', b'{"nbf":18446744073709551615,"exp":1800000600}',
    ]
    validations = [
        DEFAULT, V(validate_nbf=True), V(validate_exp=False), V(validate_exp=False, validate_nbf=True), V(leeway=0),
        V(required=()), V(required=("exp", "nbf", "sub", "iss", "aud"), iss=["i"], aud=["a"], sub="s"),
        V(validate_aud=False), V(aud=["a"]), V(iss=["i", "j"]), V(iss=[]), V(sub="s"), V(reject=1000),
        V(leeway=18446744073709551615), V(required=("iat", "jti", "exp")),
        V(leeway=10, iss=["kyc"], aud=["vault"]),
    ]
    for p in payloads:
        for v in validations:
            for now in (NOW, 0, 59):
                if now != NOW and rng.random() < 0.7:
                    continue
                c.claims("G claims", p, v, now)
    for p in payloads:
        c.decode("G decode", jtok(hdr("EdDSA"), p, ed, "EdDSA"), ed, ["EdDSA"], V(validate_nbf=True))

    # H. oversized
    for size in (4000, 8000, 11000):
        big = claims_json(exp=str(NOW + 600), pad='"' + "x" * size + '"')
        c.decode("H big payload", jtok(hdr("EdDSA"), big, ed, "EdDSA"), ed, ["EdDSA"])
    bigh = hdr("ES256", ',"pad":"' + "y" * 5000 + '"')
    c.decode("H big header", jtok(bigh, GOOD, keys["ec1"], "ES256"), keys["ec1"], ["ES256"])
    for depth in (126, 127, 128, 300):
        p = ('{"exp":' + str(NOW + 600) + ',"d":' + "[" * depth + "]" * depth + "}").encode()
        c.decode("H depth", jtok(hdr("EdDSA"), p, ed, "EdDSA"), ed, ["EdDSA"])
        c.claims("H depth", p)
    si = b64e(hdr("RS256")) + b"." + b64e(GOOD)
    for n in (513, 1024, 2000):
        c.decode("H long signature", si + b"." + b64e(bytes([1]) * n), keys["rsa4096"], ["RS256"])


def build_misc(c: Corpus, keys, rng: random.Random):
    ed, ec = keys["ed1"], keys["ec1"]
    # I. decode_header on plain tokens
    for kid in ("k1", "", 'a\\"b', "\\u00e9", "x" * 200):
        h = ('{"typ":"JWT","alg":"EdDSA","kid":"' + kid + '"}').encode()
        c.header("I header kid", jtok(h, GOOD, ed, "EdDSA"))

    # J. JWKS and thumbprints
    def b64s(b):
        return b64e(b).decode()

    x, y = ec.key[1:33], ec.key[33:]
    rsa = keys["rsa2048"]
    ec_jwk = '{"kty":"EC","crv":"P-256","x":"%s","y":"%s","kid":"%s","alg":"ES256","use":"sig"}'
    rsa_jwk = '{"kty":"RSA","n":"%s","e":"%s","kid":"%s","alg":"RS256","use":"sig"}'
    okp_jwk = '{"kty":"OKP","crv":"Ed25519","x":"%s","kid":"%s"}'
    e1 = ec_jwk % (b64s(x), b64s(y), "ec-1")
    r1 = rsa_jwk % (b64s(rsa.key), b64s(rsa.exponent), "rsa-1")
    o1 = okp_jwk % (b64s(ed.key), "ed-1")
    sets = [
        ('{"keys":[%s,%s,%s]}' % (e1, r1, o1), ["ec-1", "rsa-1", "ed-1", "none", ""]),
        ('{"keys":[%s]}' % e1, ["ec-1"]),
        ('{"keys":[]}', ["x"]),
        ('{"keys":[%s,%s]}' % (e1, e1), ["ec-1"]),
        ('{"keys":[%s]}' % (ec_jwk % (b64s(x), b64s(y), "")), [""]),
        ('{"keys":[%s]}' % (ec_jwk % (b64s(x), b64s(y), " padded ")), [" padded "]),
        ('{"keys":[%s]}' % (ec_jwk % (b64s(x), b64s(y), "k" * 128)), ["k" * 128]),
        ('{"keys":[%s]}' % (ec_jwk % (b64s(x), b64s(y), "k" * 129)), ["k" * 129]),
        ('{"keys":[%s]}' % ",".join(ec_jwk % (b64s(x), b64s(y), f"k{i}") for i in range(64)), ["k63"]),
        ('{"keys":[%s]}' % ",".join(ec_jwk % (b64s(x), b64s(y), f"k{i}") for i in range(65)), ["k1"]),
        ('{"keys":[{"kty":"EC","crv":"P-256","x":"%s","y":"%s"}]}' % (b64s(x), b64s(y)), ["x"]),
        ('{"keys":{}}', ["x"]), ('{"keys":[1]}', ["x"]), ('[]', ["x"]), ('{"keys":[%s],"keys":[]}' % e1, ["ec-1"]),
        ('{"keys":[%s]}' % (ec_jwk % (b64s(x), b64s(y) + "=", "pad")), ["pad"]),
        ('{"keys":[%s]}' % (ec_jwk % (b64s(x[:31]), b64s(y), "short")), ["short"]),
        ('{"keys":[%s]}' % (ec_jwk % (b64s(b"\x00" + x), b64s(y), "long")), ["long"]),
        ('{"keys":[%s]}' % (rsa_jwk % (b64s(rsa.key), "AQAB=", "rsa-pad")), ["rsa-pad"]),
        ('{"keys":[{"kty":"EC","crv":"P-256","x":"%s","y":"%s","kid":"\\u0065c"}]}' % (b64s(x), b64s(y)), ["ec"]),
        ('{"keys":[{"kty":"EC","crv":"P-256","x":"%s","y":"%s","kid":"\\u2003k"}]}' % (b64s(x), b64s(y)), ["\u2003k"]),
    ]
    for doc, kids in sets:
        for kid in kids:
            c.records.append(("J jwks", bytes([5]) + fld(doc.encode()) + fld(kid.encode()), jwks_expected(doc.encode(), kid)))
    for k in (keys["ec1"], keys["ec2"]):
        x, y = k.key[1:33], k.key[33:]
        c.records.append(("J thumbprint", bytes([9]) + fld(x) + fld(y), thumbprint(x, y)))
    for _ in range(20):
        x, y = os.urandom(32), os.urandom(32)
        c.records.append(("J thumbprint", bytes([9]) + fld(x) + fld(y), thumbprint(x, y)))

    # K. PEM forms
    def pem_out(args):
        return run([OPENSSL] + args).stdout

    ed_priv = Path(ed.pem).read_bytes()
    ed_pub = Path(str(ed.pem).replace(".pem", ".pub.pem")).read_bytes()
    ec_pkcs8 = Path(ec.pem).read_bytes()
    ec_sec1 = pem_out(["ec", "-in", ec.pem, "-traditional"])
    if not ec_sec1.startswith(b"-----BEGIN EC PRIVATE KEY"):
        ec_sec1 = pem_out(["pkey", "-in", ec.pem, "-traditional"])
    rsa_pem = Path(keys["rsa2048"].pem).read_bytes()
    pem_cases = [
        (1, ed_pub, "0 " + ed.key.hex()), (2, ed_priv, "0 " + ed.secret.hex()), (3, ec_pkcs8, "0 " + ec.secret.hex()),
        (1, ed_priv, "E 3"), (2, ed_pub, "E 3"), (3, ec_sec1, "E 3"), (3, ed_priv, "E 3"), (2, ec_pkcs8, "E 3"),
        (1, rsa_pem, "E 3"), (2, rsa_pem, "E 3"), (3, rsa_pem, "E 3"), (1, b"", "E 3"), (2, b"garbage", "E 3"),
        (1, ed_pub.replace(b"-----END PUBLIC KEY-----", b"-----END PRIVATE KEY-----"), "E 3"),
        (2, ed_priv[:-30] + ed_priv[-29:], "E 3"),
    ]
    for kind, text, expected in pem_cases:
        c.records.append(("K pem", bytes([6]) + fld(bytes([kind])) + fld(text), expected))

    # L. encoding: EdDSA is deterministic; ES256 must equal the RFC 6979 (p256 0.13) model
    # byte for byte and verify under the model and OpenSSL
    enc_claims = [
        GOOD, b'{"sub":"a","exp":1800000600}', b'{}', b'{"a":[1,2,{"b":null}]}', b'{"s":"\\u00e9\\n"}',
    ]
    for cl in enc_claims:
        for kid in (None, "k1", 'q"uote', "tab\there", "\u00e9"):
            h = ('{"typ":"JWT","alg":"EdDSA"' + ("" if kid is None else ',"kid":' + json_string(kid)) + "}").encode()
            si = b64e(h) + b"." + b64e(cl)
            sig = ref.ed_sign(ed.secret, si)
            assert ossl_verify(A["EdDSA"], ed.key, b"", si, sig) is True, "OpenSSL refused the model's Ed25519 signature"
            assert sig == ossl_sign(ed, "EdDSA", si), "OpenSSL and the model sign Ed25519 differently"
            wire = bytes([3]) + fld(cl) + fld(bytes([kid is not None])) + fld((kid or "").encode()) + fld(ed.secret)
            c.records.append(("L encode EdDSA", wire, "0 " + (si + b"." + b64e(sig)).decode()))
    for bad in (b"{", b"", b"{} {}", b"[1,]"):
        wire = bytes([3]) + fld(bad) + fld(b"\x00") + fld(b"") + fld(ed.secret)
        c.records.append(("L encode EdDSA", wire, f"E {ref.JSON}"))
    def es256_record(cat, cl, kid, secret: bytes):
        d = int.from_bytes(secret, "big")
        wire = bytes([4]) + fld(cl) + fld(bytes([kid is not None])) + fld((kid or "").encode()) + fld(secret)
        h = ('{"typ":"JWT","alg":"ES256"' + ("" if kid is None else ',"kid":' + json_string(kid)) + "}").encode()
        si = b64e(h) + b"." + b64e(cl)
        exact = "0 " + (si + b"." + b64e(ref.es256_sign_rfc6979(d, si))).decode()
        c.records.append((cat, wire, ("ES256", si, ref.p256_public(d), exact)))
        return si

    for cl in enc_claims:
        for kid in (None, "apple-kid"):
            es256_record("L encode ES256", cl, kid, ec.secret)
    # Known answers with the RFC 6979 A.2.5 P-256 key. The second signing
    # input was searched for (target/dgn, about 2^31 SHA-256 trials) so that
    # its SHA-256 is >= n: p256 0.13 derives the nonce from the unreduced
    # digest, strict RFC 6979 from the digest mod n, and the two signatures
    # differ (review finding F1 of p256).
    x6979 = (0xC9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721).to_bytes(32, "big")
    es256_record("L encode ES256 known", b'{"sub":"apple"}', "k1", x6979)
    si = es256_record("L encode ES256 digest>=n", b'{"sub":"digest-at-least-n","nonce":"0000758d4361"}', None, x6979)
    assert int.from_bytes(hashlib.sha256(si).digest(), "big") >= ref.PN, "the digest >= n signing input is not"

    # M. HOTP / TOTP
    rfc4226 = [755224, 287082, 359152, 969429, 338314, 254676, 287922, 162583, 399871, 520489]
    k20 = b"12345678901234567890"
    for i, code in enumerate(rfc4226):
        c.records.append(("M rfc4226", bytes([7]) + fld(k20) + num(i) + num(6) + num(1), str(code)))
    seeds = {1: k20, 2: b"12345678901234567890123456789012", 3: b"1234567890" * 6 + b"1234"}
    rfc6238 = {
        59: (94287082, 46119246, 90693936), 1111111109: (7081804, 68084774, 25091201),
        1111111111: (14050471, 67062674, 99943326), 1234567890: (89005924, 91819424, 93441116),
        2000000000: (69279037, 90698825, 38618901), 20000000000: (65353130, 77737706, 47863826),
    }
    for t, codes in rfc6238.items():
        for alg in (1, 2, 3):
            c.records.append(("M rfc6238", bytes([7]) + fld(seeds[alg]) + num(t // 30) + num(8) + num(alg), str(codes[alg - 1])))
    for _ in range(400):
        alg = rng.choice((1, 2, 3))
        key = os.urandom(rng.choice((0, 1, 10, 20, 32, 64, 65, 128, 200)))
        counter = rng.choice((0, 1, 2 ** 32, 2 ** 63, 2 ** 64 - 1, rng.randrange(2 ** 64)))
        digits = rng.choice((6, 7, 8))
        c.records.append(("M hotp", bytes([7]) + fld(key) + num(counter) + num(digits) + num(alg),
                          str(hotp(alg, key, counter, digits))))
    for _ in range(150):
        key = os.urandom(20)
        counter = rng.choice((0, 1, 2, rng.randrange(10 ** 8)))
        before, after, digits = rng.randrange(4), rng.randrange(4), rng.choice((6, 8))
        target = counter + rng.randrange(-4, 5)
        code = hotp(1, key, max(target, 0), digits) if rng.random() < 0.7 else rng.randrange(10 ** digits)
        c.records.append(("M window", bytes([8]) + fld(key) + num(counter) + num(before) + num(after) + num(code) + num(digits),
                          window_expected(key, counter, before, after, code, digits)))
    for _ in range(400):
        key = os.urandom(rng.choice((10, 20, 32)))
        counter = rng.choice((0, 1, 2, rng.randrange(10 ** 8)))
        has_last = rng.random() < 0.5
        last = max(counter + rng.randrange(-3, 3), 0) if has_last else 0
        target = counter + rng.randrange(-2, 3)
        code = hotp(1, key, target, 6) if target >= 0 and rng.random() < 0.8 else rng.randrange(10 ** 6)
        c.records.append(("M backend", bytes([11]) + fld(key) + num(counter) + num(int(has_last)) + num(last) + num(code),
                          backend_expected(key, counter, has_last, last, code)))
    for text, digits in ((b"123456", 6), (b"000000", 6), (b"12345", 6), (b"1234567", 6), (b"12345a", 6), (b" 23456", 6),
                         (b"12345678", 8), (b"99999999", 8), (b"", 6), (b"+12345", 6), (b"\xd9\xa1\xd9\xa2\xd9\xa3", 3),
                         (b"123456", 7), (b"1234567", 7), (b"00000000", 8)):
        ok = len(text) == digits and all(48 <= b <= 57 for b in text)
        c.records.append(("M parse", bytes([12]) + fld(text) + num(digits), f"0 {int(text)}" if ok else "E"))


def json_string(s: str) -> str:
    out = ['"']
    for ch in s:
        o = ord(ch)
        if ch == '"':
            out.append('\\"')
        elif ch == "\\":
            out.append("\\\\")
        elif ch in "\b\t\n\f\r":
            out.append({"\b": "\\b", "\t": "\\t", "\n": "\\n", "\f": "\\f", "\r": "\\r"}[ch])
        elif o < 0x20:
            out.append("\\u%04x" % o)
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def thumbprint(x: bytes, y: bytes) -> str:
    doc = ('{"crv":"P-256","kty":"EC","x":"%s","y":"%s"}' % (b64e(x).decode(), b64e(y).decode())).encode()
    return b64e(hashlib.sha256(doc).digest()).decode()


def jwks_expected(doc: bytes, kid: str) -> str:
    """The model of the backend's JwkSet loading (validate_jwks) and lookup."""
    if len(doc) > 262144:
        return f"E {ref.JSON}"
    try:
        root = ref.json_parse(doc)
    except ref.JsonError:
        return f"E {ref.JSON}"
    if root[0] != "obj":
        return f"E {ref.JSON}"
    ok, keys_node = ref.lookup(root, "keys")
    if not ok or keys_node is None or keys_node[0] != "arr":
        return f"E {ref.JSON}"
    keys = keys_node[1]
    if not 1 <= len(keys) <= 64:
        return f"E {ref.JSON}"
    seen = set()
    for kn in keys:
        if not jwk_key_ok(kn):
            return f"E {ref.JSON}"
        ok, kidn = ref.lookup(kn, "kid")
        if not ok or kidn is None or kidn[0] != "str":
            return f"E {ref.JSON}"
        kv = kidn[1]
        if not 1 <= len(kv.encode()) <= 128 or kv != rust_trim(kv):
            return f"E {ref.JSON}"
        if kv in seen:
            return f"E {ref.JSON}"
        seen.add(kv)
    line = f"0 {len(keys)}"
    for kn in keys:
        ok, kidn = ref.lookup(kn, "kid")
        if kidn[1] == kid:
            return line + " K" + describe_jwk(kn)
    return line + " N"


# Rust `char::is_whitespace` (Unicode White_Space), which `str::trim` uses.
RUST_WS = set(map(chr, list(range(0x09, 0x0E)) + [0x20, 0x85, 0xA0, 0x1680] + list(range(0x2000, 0x200B))
                  + [0x2028, 0x2029, 0x202F, 0x205F, 0x3000]))


def rust_trim(s: str) -> str:
    i, j = 0, len(s)
    while i < j and s[i] in RUST_WS:
        i += 1
    while j > i and s[j - 1] in RUST_WS:
        j -= 1
    return s[i:j]


def jwk_key_ok(kn) -> bool:
    """The backend's `JwkKey` deserialization: an object whose kid, kty, n,
    e, x, y, crv, alg, use are each absent, null or a string."""
    if kn[0] != "obj":
        return False
    for name in ("kid", "kty", "n", "e", "x", "y", "crv", "alg", "use"):
        ok, m = ref.lookup(kn, name)
        if not ok:
            return False
        if m is not None and not ref.is_null(m) and m[0] != "str":
            return False
    return True


def member_raw(kn, name, capacity):
    """jwt_jwk::member_base64 into `capacity` bytes: (bytes, None) or
    (None, error code)."""
    ok, m = ref.lookup(kn, name)
    if not ok:
        return None, ref.JSON
    if m is None or ref.is_null(m):
        return None, ref.NOT_FOUND
    if m[0] != "str":
        return None, ref.JSON
    if len(m[1].encode()) > 2048:
        return None, ref.BUFFER
    raw = ref.b64d(m[1].encode())
    if raw is None:
        return None, ref.BASE64
    if len(raw) > capacity:
        return None, ref.BUFFER
    return raw, None


def member_b64(kn, name):
    raw, err = member_raw(kn, name, 1536)
    return f" E{err}" if raw is None else " " + raw.hex()


def describe_jwk(kn) -> str:
    def is_(name, value):
        ok, m = ref.lookup(kn, name)
        return ok and m is not None and m[0] == "str" and m[1] == value

    if is_("kty", "EC"):
        x, err = member_raw(kn, "x", 64)
        if x is None:
            return f" EC E{ref.INVALID_KEY if err == ref.BUFFER else err}"
        y, err = member_raw(kn, "y", 64 - len(x))
        if y is None:
            return f" EC E{ref.INVALID_KEY if err == ref.BUFFER else err}"
        if len(x) + len(y) != 64:
            return f" EC E{ref.INVALID_KEY}"
        point = b"\x04" + x + y
        return " EC " + point.hex() + " " + thumbprint(point[1:33], point[33:])
    if is_("kty", "RSA"):
        return " RSA" + member_b64(kn, "n") + member_b64(kn, "e")
    if is_("kty", "OKP"):
        return " OKP" + member_b64(kn, "x")
    return " other"


def hotp(alg, key, counter, digits):
    dig = {1: hashlib.sha1, 2: hashlib.sha256, 3: hashlib.sha512}[alg]
    mac = hmac.new(key, struct.pack(">Q", counter), dig).digest()
    off = mac[-1] & 0x0F
    v = int.from_bytes(mac[off:off + 4], "big") & 0x7FFFFFFF
    return v % (10 ** digits)


def window_expected(key, counter, before, after, code, digits):
    lo = counter - before if counter >= before else 0
    for s in range(lo, counter + after + 1):
        if s >= 2 ** 64:
            break
        if hotp(1, key, s, digits) == code:
            return f"0 {s}"
    return "E"


def backend_expected(key, counter, has_last, last, code):
    """niue-fi-core backend auth.rs verify_totp: steps counter-1..counter+1,
    a step must be above the last accepted one, the first match wins."""
    for i in range(3):
        if counter + i == 0:
            continue
        step = counter + i - 1
        if has_last and step <= last:
            continue
        if hotp(1, key, step, 6) == code:
            return f"0 {step}"
    return "E"


# ------------------------------------------------------------- run
# N. claim matrix: every registered claim in every state, with and without it
# in the required set, with and without an expected value (iss/aud/sub) or
# its validation switch (exp/nbf), through the claims op and through decode.
MATRIX_VALUES = {
    "iss": [("absent", None), ("right", '"svc"'), ("right in array", '["x","svc"]'), ("wrong", '"other"'),
            ("wrong array", '["x"]'), ("empty array", "[]"), ("null", "null"), ("number", "7"), ("bool", "true"),
            ("object", '{"a":"svc"}'), ("float", "1.5"), ("array of number", "[7]")],
    "sub": [("absent", None), ("right", '"svc"'), ("wrong", '"other"'), ("null", "null"), ("number", "7"),
            ("bool", "true"), ("float", "1.5"), ("object", '{"a":"svc"}'), ("empty array", "[]"), ("array", '["svc"]')],
    "exp": [("absent", None), ("right", str(NOW + 600)), ("at leeway", str(NOW - 60)), ("expired", str(NOW - 61)),
            ("null", "null"), ("string", '"%d"' % (NOW + 600)), ("float", "1800000600.0"), ("negative", "-1"),
            ("bool", "true"), ("2^64", "18446744073709551616"), ("empty array", "[]"), ("empty object", "{}"),
            ("array", "[1800000600]")],
    "nbf": [("absent", None), ("right", str(NOW - 600)), ("at leeway", str(NOW + 60)), ("immature", str(NOW + 61)),
            ("null", "null"), ("string", '"%d"' % (NOW - 600)), ("float", "1.5"), ("negative", "-1"), ("bool", "false"),
            ("2^64", "18446744073709551616"), ("empty array", "[]"), ("empty object", "{}"), ("array", "[1]")],
}
MATRIX_VALUES["aud"] = MATRIX_VALUES["iss"]


def matrix_cases():
    """(claim, value name, payload, Validation) for the whole matrix."""
    out = []
    for claim, values in MATRIX_VALUES.items():
        for vname, raw in values:
            members = {}
            if claim != "exp":
                members["exp"] = str(NOW + 600)
            if raw is not None:
                members[claim] = raw
            payload = claims_json(**members)
            for required in (False, True):
                req = (claim,) if required else ()
                if claim in ("iss", "aud", "sub"):
                    for expected in (False, True):
                        kw = {claim: (["svc"] if claim != "sub" else "svc")} if expected else {}
                        switches = (True, False) if claim == "aud" else (True,)
                        for vaud in switches:
                            out.append((claim, vname, payload, V(required=req, validate_aud=vaud, **kw),
                                        (required, expected, vaud)))
                else:
                    for vexp in (True, False):
                        for vnbf in (True, False):
                            out.append((claim, vname, payload, V(required=req, validate_exp=vexp, validate_nbf=vnbf),
                                        (required, vexp, vnbf)))
    return out


def build_matrix(c: Corpus, keys):
    ed = keys["ed1"]
    tokens = {}
    for claim, vname, payload, v, _ in matrix_cases():
        c.claims(f"N claims {claim} {vname}", payload, v)
        if payload not in tokens:
            tokens[payload] = jtok(hdr("EdDSA"), payload, ed, "EdDSA")
        c.decode(f"N decode {claim} {vname}", tokens[payload], ed, ["EdDSA"], v)


def matrix_table() -> str:
    """The model's outcome for every matrix cell, as Markdown (NOTES.md)."""
    names = {0: "pass", 4: "MISSING", 5: "EXPIRED", 6: "INV_ISS", 7: "INV_AUD", 8: "INV_SUB", 9: "IMMATURE",
             12: "EXP_FORMAT", 13: "NBF_FORMAT", 15: "JSON"}
    rows = {}
    for claim, vname, payload, v, key in matrix_cases():
        try:
            view = ref.claims_view(ref.json_parse(payload))
            code = ref.JSON if view is None else ref.validate(view, v.model(), NOW)
        except ref.JsonError:
            code = ref.JSON
        rows.setdefault((claim, vname), {})[key] = names.get(code, str(code))
    lines = []
    for claim in ("iss", "aud", "sub", "exp", "nbf"):
        if claim in ("iss", "sub"):
            cols = [(r, e, True) for r in (False, True) for e in (False, True)]
            head = ["not required, none expected", "not required, expected", "required, none expected",
                    "required, expected"]
        elif claim == "aud":
            cols = [(r, e, va) for r in (False, True) for e in (False, True) for va in (True, False)]
            head = [f"{'req' if r else 'not req'}, {'expected' if e else 'none expected'}, "
                    f"validate_aud {'on' if va else 'off'}" for r, e, va in cols]
        else:
            cols = [(r, ve, vn) for r in (False, True) for ve in (True, False) for vn in (True, False)]
            head = [f"{'req' if r else 'not req'}, exp {'on' if ve else 'off'}, nbf {'on' if vn else 'off'}"
                    for r, ve, vn in cols]
        lines.append(f"`{claim}` (expected value `svc` where one is set):\n")
        lines.append("| value | " + " | ".join(head) + " |")
        lines.append("|---|" + "---|" * len(head))
        for vname, _ in MATRIX_VALUES[claim]:
            lines.append(f"| {vname} | " + " | ".join(rows[(claim, vname)][k] for k in cols) + " |")
        lines.append("")
    return "\n".join(lines)


def build_driver(kamotsu: Path):
    env = dict(os.environ, XDG_CACHE_HOME=str(HERE / "target" / "xdg-cache"))
    r = subprocess.run([str(kamotsu), "build"], cwd=HERE, env=env, capture_output=True)
    if r.returncode != 0:
        sys.stdout.write(r.stdout.decode(errors="replace")[-4000:])
        sys.stdout.write(r.stderr.decode(errors="replace")[-4000:])
        raise SystemExit("driver build failed")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kamotsu", type=Path, required=True)
    ap.add_argument("--seed", type=int, default=20261219)
    ap.add_argument("--no-build", action="store_true")
    ap.add_argument("--generate-only", action="store_true", help="build the corpus and stop")
    ap.add_argument("--matrix-table", action="store_true", help="print the model's claim matrix (NOTES.md) and stop")
    args = ap.parse_args()
    WORK.mkdir(parents=True, exist_ok=True)
    rng = random.Random(args.seed)
    keys = make_keys()
    c = Corpus()
    if args.matrix_table:
        print(matrix_table())
        return 0
    build(c, keys, rng)
    build_misc(c, keys, rng)
    build_matrix(c, keys)
    if args.generate_only:
        cats = {}
        for cat, _, _ in c.records:
            cats[cat.split()[0]] = cats.get(cat.split()[0], 0) + 1
        print(f"records: {len(c.records)}", cats)
        x = c.xcheck
        print(f"OpenSSL cross-check: {x['agree']} agree, {len(x['disagree'])} disagree, {x['skipped']} skipped; "
              f"{SIGN_CALLS[0]} OpenSSL signatures")
        for d in x["disagree"][:20]:
            print("  disagree:", d)
        for d in sorted(set(x["known"])):
            print("  known difference:", d)
        return 0
    if not args.no_build:
        build_driver(args.kamotsu.resolve())
    stdin = b"".join(w for _, w, _ in c.records)
    r = subprocess.run([str(BINARY)], input=stdin, capture_output=True)
    lines = r.stdout.decode(errors="replace").splitlines()
    mismatches, by_cat = [], {}
    for i, (cat, _, expected) in enumerate(c.records):
        got = lines[i] if i < len(lines) else "<missing>"
        if isinstance(expected, tuple):
            ok = es256_token_ok(expected, got)
            shown = f"RFC 6979 ES256 token {expected[3][:60]!r}... (verifiable by the model and OpenSSL)"
        else:
            ok = got == expected
            shown = expected
        top = cat.split()[0]
        tot = by_cat.setdefault(top, [0, 0])
        tot[0] += 1
        tot[1] += ok
        if not ok:
            mismatches.append((i, cat, shown, got))
    decode_records = sum(1 for _, w, _ in c.records if w[0] == 1)
    print(f"records: {len(c.records)} ({decode_records} decode); driver exit {r.returncode}, {len(lines)} lines")
    for top in sorted(by_cat):
        print(f"  {top}: {by_cat[top][1]} of {by_cat[top][0]} match")
    x = c.xcheck
    print(f"OpenSSL signature cross-check: {x['agree']} agree, {len(x['disagree'])} disagree, {x['skipped']} skipped "
          f"(key OpenSSL cannot load, or RSA outside 2048..4096 bits); {SIGN_CALLS[0]} OpenSSL signatures")
    for d in x["disagree"][:20]:
        print("  disagree:", d)
    for d in sorted(set(x["known"])):
        print("  known difference:", d)
    for m in mismatches[:40]:
        print(f"  MISMATCH #{m[0]} [{m[1]}]: expected {m[2]!r}, got {m[3]!r}")
    ok = not mismatches and not x["disagree"] and r.returncode == 0 and len(lines) == len(c.records)
    print("PASS" if ok else f"FAIL ({len(mismatches)} mismatches)")
    return 0 if ok else 1


def es256_token_ok(expected, got: str) -> bool:
    _, signing_input, point, exact = expected
    if got != exact or not got.startswith("0 "):
        return False
    token = got[2:].encode()
    si, _, sb = token.rpartition(b".")
    if si != signing_input:
        return False
    sig = ref.b64d(sb)
    if sig is None or len(sig) != 64:
        return False
    return ref.es256_verify(point, si, sig) and ossl_verify(A["ES256"], point, b"", si, sig) is True


if __name__ == "__main__":
    sys.exit(main())
