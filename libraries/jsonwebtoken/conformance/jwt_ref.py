"""Independent Python model of jsonwebtoken 10.4.0 `decode` as the Niue
services run it (aws_lc_rs backend, Kasumi's serde_json 1.0.151 fork with
`arbitrary_precision`).

Every rule here was written from the crate and serde sources, not from the
Makoto port:

- splitting: decoding.rs `expect_two!(token.rsplitn(2, b'.'))` twice;
- base64: base64 0.22 `URL_SAFE_NO_PAD` (no padding, canonical trailing bits,
  length % 4 != 1, URL-safe alphabet);
- header: header.rs `Header` with `#[serde(flatten)] extras:
  HashMap<String, String>`, derived `Algorithm`, jwk.rs `Jwk`;
- claims: validation.rs `ClaimsForValidation`, `TryParse`, `numeric_type`
  and `validate`;
- crypto: Ed25519 (RFC 8032, cofactorless, as AWS-LC), ECDSA P-256 with
  SHA-256 (r, s in [1, n-1], high S accepted), RSASSA-PKCS1-v1_5 SHA-256.

The JSON reader is strict RFC 8259 with serde_json's depth limit, applied to
the whole document (the Makoto port's documented stricter choice; see
NOTES.md "Differences").
"""
import hashlib
import hmac
import os

# ----------------------------------------------------------------- errors
OK = 0
INVALID_TOKEN = 1
INVALID_SIGNATURE = 2
INVALID_KEY_FORMAT = 3
MISSING_REQUIRED_CLAIM = 4
EXPIRED_SIGNATURE = 5
INVALID_ISSUER = 6
INVALID_AUDIENCE = 7
INVALID_SUBJECT = 8
IMMATURE_SIGNATURE = 9
INVALID_ALGORITHM = 10
MISSING_ALGORITHM = 11
INVALID_EXP_FORMAT = 12
INVALID_NBF_FORMAT = 13
BASE64 = 14
JSON = 15
INVALID_KEY = 16
BUFFER = 17
UNSUPPORTED = 18
NOT_FOUND = 19

ALGS = ["HS256", "HS384", "HS512", "ES256", "ES384", "RS256", "RS384", "RS512",
        "PS256", "PS384", "PS512", "EdDSA"]
ALG_CODE = {name: i + 1 for i, name in enumerate(ALGS)}
FAMILY_HMAC, FAMILY_RSA, FAMILY_EC, FAMILY_ED = 1, 2, 3, 4


def family(alg):
    if 1 <= alg <= 3:
        return FAMILY_HMAC
    if 6 <= alg <= 11:
        return FAMILY_RSA
    if alg in (4, 5):
        return FAMILY_EC
    if alg == 12:
        return FAMILY_ED
    return 0


# ----------------------------------------------------------------- base64
B64URL = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"
B64VAL = {c: i for i, c in enumerate(B64URL)}


def b64d(s: bytes):
    """base64 0.22 URL_SAFE_NO_PAD decode, or None."""
    if len(s) % 4 == 1:
        return None
    vals = []
    for c in s:
        if c not in B64VAL:
            return None
        vals.append(B64VAL[c])
    out = bytearray()
    for i in range(0, len(vals) - len(vals) % 4, 4):
        v = (vals[i] << 18) | (vals[i + 1] << 12) | (vals[i + 2] << 6) | vals[i + 3]
        out += v.to_bytes(3, "big")
    rem = vals[len(vals) - len(vals) % 4:]
    if len(rem) == 2:
        if rem[1] & 0x0F:
            return None
        out.append((rem[0] << 2) | (rem[1] >> 4))
    elif len(rem) == 3:
        if rem[2] & 0x03:
            return None
        v = (rem[0] << 12) | (rem[1] << 6) | rem[2]
        out += (v >> 2).to_bytes(2, "big")
    return bytes(out)


def b64e(b: bytes) -> bytes:
    import base64
    return base64.urlsafe_b64encode(b).rstrip(b"=")


# ------------------------------------------------------------------- JSON
class JsonError(Exception):
    pass


DEPTH = 127  # serde_json: at most 127 nested containers


def json_parse(data: bytes):
    """Strict RFC 8259 parse into nodes: ('obj', [(key, node)]), ('arr',
    [node]), ('str', text), ('num', text), ('lit', 'true'|'false'|'null')."""
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        raise JsonError("utf8")
    pos = [0]
    n = len(text)

    def ws():
        while pos[0] < n and text[pos[0]] in " \t\n\r":
            pos[0] += 1

    def string():
        assert text[pos[0]] == '"'
        pos[0] += 1
        out = []
        while True:
            if pos[0] >= n:
                raise JsonError("eof")
            c = text[pos[0]]
            if c == '"':
                pos[0] += 1
                return "".join(out)
            if ord(c) < 0x20:
                raise JsonError("control")
            if c == "\\":
                if pos[0] + 1 >= n:
                    raise JsonError("eof")
                e = text[pos[0] + 1]
                if e in '"\\/':
                    out.append(e)
                    pos[0] += 2
                elif e in "bfnrt":
                    out.append({"b": "\b", "f": "\f", "n": "\n", "r": "\r", "t": "\t"}[e])
                    pos[0] += 2
                elif e == "u":
                    h = text[pos[0] + 2:pos[0] + 6]
                    if len(h) != 4 or any(x not in "0123456789abcdefABCDEF" for x in h):
                        raise JsonError("escape")
                    cp = int(h, 16)
                    pos[0] += 6
                    if 0xD800 <= cp <= 0xDBFF:
                        h2 = text[pos[0]:pos[0] + 6]
                        if len(h2) != 6 or h2[:2] != "\\u" or any(
                                x not in "0123456789abcdefABCDEF" for x in h2[2:]):
                            raise JsonError("surrogate")
                        lo = int(h2[2:], 16)
                        if not 0xDC00 <= lo <= 0xDFFF:
                            raise JsonError("surrogate")
                        cp = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00)
                        pos[0] += 6
                    elif 0xDC00 <= cp <= 0xDFFF:
                        raise JsonError("surrogate")
                    out.append(chr(cp))
                else:
                    raise JsonError("escape")
            else:
                out.append(c)
                pos[0] += 1

    def number():
        start = pos[0]
        if pos[0] < n and text[pos[0]] == "-":
            pos[0] += 1
        if pos[0] >= n:
            raise JsonError("number")
        if text[pos[0]] == "0":
            pos[0] += 1
        elif "1" <= text[pos[0]] <= "9":
            while pos[0] < n and "0" <= text[pos[0]] <= "9":
                pos[0] += 1
        else:
            raise JsonError("number")
        if pos[0] < n and text[pos[0]] == ".":
            pos[0] += 1
            d = pos[0]
            while pos[0] < n and "0" <= text[pos[0]] <= "9":
                pos[0] += 1
            if pos[0] == d:
                raise JsonError("number")
        if pos[0] < n and text[pos[0]] in "eE":
            pos[0] += 1
            if pos[0] < n and text[pos[0]] in "+-":
                pos[0] += 1
            d = pos[0]
            while pos[0] < n and "0" <= text[pos[0]] <= "9":
                pos[0] += 1
            if pos[0] == d:
                raise JsonError("number")
        return ("num", text[start:pos[0]])

    def value(depth):
        ws()
        if pos[0] >= n:
            raise JsonError("eof")
        c = text[pos[0]]
        if c == "{":
            if depth + 1 > DEPTH:
                raise JsonError("depth")
            pos[0] += 1
            members = []
            ws()
            if pos[0] < n and text[pos[0]] == "}":
                pos[0] += 1
                return ("obj", members)
            while True:
                ws()
                if pos[0] >= n or text[pos[0]] != '"':
                    raise JsonError("key")
                k = string()
                ws()
                if pos[0] >= n or text[pos[0]] != ":":
                    raise JsonError("colon")
                pos[0] += 1
                v = value(depth + 1)
                members.append((k, v))
                ws()
                if pos[0] < n and text[pos[0]] == ",":
                    pos[0] += 1
                    continue
                if pos[0] < n and text[pos[0]] == "}":
                    pos[0] += 1
                    return ("obj", members)
                raise JsonError("object")
        if c == "[":
            if depth + 1 > DEPTH:
                raise JsonError("depth")
            pos[0] += 1
            items = []
            ws()
            if pos[0] < n and text[pos[0]] == "]":
                pos[0] += 1
                return ("arr", items)
            while True:
                items.append(value(depth + 1))
                ws()
                if pos[0] < n and text[pos[0]] == ",":
                    pos[0] += 1
                    continue
                if pos[0] < n and text[pos[0]] == "]":
                    pos[0] += 1
                    return ("arr", items)
                raise JsonError("array")
        if c == '"':
            return ("str", string())
        if c == "-" or "0" <= c <= "9":
            return number()
        for lit in ("true", "false", "null"):
            if text.startswith(lit, pos[0]):
                pos[0] += len(lit)
                return ("lit", lit)
        raise JsonError("value")

    root = value(0)
    ws()
    if pos[0] != n:
        raise JsonError("trailing")
    return root


def is_null(v):
    return v == ("lit", "null")


def lookup(obj, name):
    """serde derive field lookup: (ok, value or None); ok False on a repeat."""
    found = None
    for k, v in obj[1]:
        if k == name:
            if found is not None:
                return False, None
            found = v
    return True, found


# ------------------------------------------------------------------ header
HEADER_STRINGS = ["typ", "cty", "jku", "kid", "x5u", "x5t", "x5t#S256", "enc", "zip", "url", "nonce"]
HEADER_LISTS = ["x5c", "crit"]
HEADER_KNOWN = set(HEADER_STRINGS + HEADER_LISTS + ["alg", "jwk"])


def str_list(v):
    return v[0] == "arr" and all(x[0] == "str" for x in v[1])


def unit_variant_ref(v, names):
    """Derived unit enum through serde's ContentRefDeserializer."""
    if v[0] == "str":
        return v[1] in names
    if v[0] == "obj" and len(v[1]) == 1:
        k, inner = v[1][0]
        return k in names and is_null(inner)
    return False


def key_algorithm_ok(v):
    """Option<KeyAlgorithm> (#[serde(other)]) through the owned content
    deserializer: any string, or a one-member map whose value is null or {}."""
    if v is None or is_null(v):
        return True
    if v[0] == "str":
        return True
    if v[0] == "obj" and len(v[1]) == 1:
        inner = v[1][0][1]
        return is_null(inner) or inner == ("obj", [])
    return False


CURVES = ["P-256", "P-384", "P-521", "Ed25519"]


def crate_jwk_ok(v):
    if v[0] != "obj":
        return False
    for name, kind in [("use", "s"), ("key_ops", "l"), ("alg", "a"), ("kid", "s"), ("x5u", "s"),
                       ("x5c", "l"), ("x5t", "s"), ("x5t#S256", "s")]:
        ok, m = lookup(v, name)
        if not ok:
            return False
        if m is None or is_null(m):
            continue
        if kind == "s" and m[0] != "str":
            return False
        if kind == "l" and not str_list(m):
            return False
        if kind == "a" and not key_algorithm_ok(m):
            return False

    def field_str(name):
        ok, m = lookup(v, name)
        return ok and m is not None and m[0] == "str"

    def kty(name):
        ok, m = lookup(v, "kty")
        return ok and m is not None and unit_variant_ref(m, [name])

    def crv():
        ok, m = lookup(v, "crv")
        return ok and m is not None and unit_variant_ref(m, CURVES)

    if kty("EC") and crv() and field_str("x") and field_str("y"):
        return True
    if kty("RSA") and field_str("n") and field_str("e"):
        return True
    if kty("oct") and field_str("k"):
        return True
    return kty("OKP") and crv() and field_str("x")


def alg_value(v):
    if v[0] == "str":
        return ALG_CODE.get(v[1], 0)
    if v[0] == "obj" and len(v[1]) == 1:
        k, inner = v[1][0]
        if is_null(inner):
            return ALG_CODE.get(k, 0)
    return 0


def parse_header(data: bytes):
    """(error, alg, header dict) for the decoded header bytes."""
    try:
        root = json_parse(data)
    except JsonError:
        return JSON, 0, None
    if root[0] != "obj":
        return JSON, 0, None
    seen = {}
    for k, v in root[1]:
        if k in HEADER_KNOWN:
            if k in seen:
                return JSON, 0, None
            seen[k] = v
        elif v[0] != "str":
            return JSON, 0, None
    if "alg" not in seen:
        return JSON, 0, None
    alg = alg_value(seen["alg"])
    if alg == 0:
        return JSON, 0, None
    for k in HEADER_STRINGS:
        if k in seen and not is_null(seen[k]) and seen[k][0] != "str":
            return JSON, 0, None
    for k in HEADER_LISTS:
        if k in seen and not is_null(seen[k]) and not str_list(seen[k]):
            return JSON, 0, None
    if "jwk" in seen and not is_null(seen["jwk"]) and not crate_jwk_ok(seen["jwk"]):
        return JSON, 0, None
    return OK, alg, seen


# ------------------------------------------------------------------ claims
NOT_PRESENT, FAILED, PARSED = 0, 1, 2


class Stuck(Exception):
    """A field deserializer left a container unconsumed: decode fails."""


def numeric(v):
    if v[0] in ("arr", "obj"):
        if v[1]:
            raise Stuck()
        return (FAILED, 0)
    if v[0] != "num":
        return (FAILED, 0)
    t = v[1]
    if t.startswith("-") or "." in t or "e" in t or "E" in t:
        return (FAILED, 0)
    x = int(t)
    if x > 2 ** 64 - 1:
        return (FAILED, 0)
    return (PARSED, x)


def text(v):
    if v[0] in ("arr", "obj"):
        raise Stuck()
    if is_null(v):
        return (NOT_PRESENT, None)
    if v[0] == "str":
        return (PARSED, v[1])
    return (FAILED, None)


def text_or_set(v):
    if is_null(v):
        return (NOT_PRESENT, None)
    if v[0] == "str":
        return (PARSED, v[1])
    if v[0] == "arr" and all(x[0] == "str" for x in v[1]):
        return (PARSED, set(x[1] for x in v[1]))
    return (FAILED, None)


def claims_view(root):
    """ClaimsForValidation, or None when its deserialization fails."""
    try:
        if root[0] == "arr":
            if len(root[1]) != 5:
                return None
            e = root[1]
            return {"exp": numeric(e[0]), "nbf": numeric(e[1]), "sub": text(e[2]),
                    "iss": text_or_set(e[3]), "aud": text_or_set(e[4])}
        if root[0] != "obj":
            return None
        view = {}
        for name, fn in [("exp", numeric), ("nbf", numeric), ("sub", text), ("iss", text_or_set),
                         ("aud", text_or_set)]:
            ok, v = lookup(root, name)
            if not ok:
                return None
            if v is None:
                view[name] = (NOT_PRESENT, 0 if name in ("exp", "nbf") else None)
            else:
                view[name] = fn(v)
        return view
    except Stuck:
        return None


class Validation:
    def __init__(self, required=("exp",), leeway=60, reject=0, validate_exp=True,
                 validate_nbf=False, validate_aud=True, iss=None, aud=None, sub=None):
        self.required = set(required)
        self.leeway = leeway
        self.reject = reject
        self.validate_exp = validate_exp
        self.validate_nbf = validate_nbf
        self.validate_aud = validate_aud
        self.iss = iss
        self.aud = aud
        self.sub = sub


M64 = 2 ** 64


def matches(claim, expected):
    value = claim[1]
    if isinstance(value, set):
        return bool(value & set(expected))
    return value in expected


def validate(c, v: Validation, now: int):
    for name in ("exp", "sub", "iss", "aud", "nbf"):
        if name in v.required and c[name][0] != PARSED:
            return MISSING_REQUIRED_CLAIM
    if v.validate_exp or v.validate_nbf:
        if v.validate_exp and c["exp"][0] == FAILED:
            return INVALID_EXP_FORMAT
        if v.validate_nbf and c["nbf"][0] == FAILED:
            return INVALID_NBF_FORMAT
        exp_parsed = c["exp"][0] == PARSED
        if exp_parsed and c["exp"][1] < v.reject:
            return INVALID_TOKEN
        if exp_parsed and v.validate_exp and c["exp"][1] - v.reject < (now - v.leeway) % M64:
            return EXPIRED_SIGNATURE
        if c["nbf"][0] == PARSED and v.validate_nbf and c["nbf"][1] > (now + v.leeway) % M64:
            return IMMATURE_SIGNATURE
    if v.sub is not None and c["sub"][0] == PARSED and c["sub"][1] != v.sub:
        return INVALID_SUBJECT
    if v.iss is not None and c["iss"][0] == PARSED and not matches(c["iss"], v.iss):
        return INVALID_ISSUER
    if not v.validate_aud:
        return OK
    if c["aud"][0] == PARSED:
        if v.aud is None or not matches(c["aud"], v.aud):
            return INVALID_AUDIENCE
    return OK


# ------------------------------------------------------------------ crypto
# Ed25519 (RFC 8032), written for this harness.
P = 2 ** 255 - 19
L = 2 ** 252 + 27742317777372353535851937790883648493
D = (-121665 * pow(121666, P - 2, P)) % P
SQRT_M1 = pow(2, (P - 1) // 4, P)


def _ed_add(a, b):
    x1, y1, z1, t1 = a
    x2, y2, z2, t2 = b
    A = (y1 - x1) * (y2 - x2) % P
    B = (y1 + x1) * (y2 + x2) % P
    C = 2 * t1 * t2 * D % P
    Dd = 2 * z1 * z2 % P
    E, F, G, H = B - A, Dd - C, Dd + C, B + A
    return (E * F % P, G * H % P, F * G % P, E * H % P)


def _ed_mul(s, pt):
    q = (0, 1, 1, 0)
    while s > 0:
        if s & 1:
            q = _ed_add(q, pt)
        pt = _ed_add(pt, pt)
        s >>= 1
    return q


def _ed_enc(pt):
    x, y, z, _ = pt
    zi = pow(z, P - 2, P)
    x, y = x * zi % P, y * zi % P
    return (y | ((x & 1) << 255)).to_bytes(32, "little")


def _ed_dec(b):
    """Decompression as AWS-LC decides it before ED25519_verify: s2n-bignum
    `edwards25519_decode` (x86-64, aarch64) and the portable
    `x25519_ge_frombytes_vartime` both refuse y >= p; s2n also refuses x = 0
    with the sign bit set."""
    v = int.from_bytes(b, "little")
    sign = v >> 255
    y = v & ((1 << 255) - 1)
    if y >= P:
        return None
    x2 = (y * y - 1) * pow(D * y * y + 1, P - 2, P) % P
    x = pow(x2, (P + 3) // 8, P)
    if (x * x - x2) % P:
        x = x * SQRT_M1 % P
    if (x * x - x2) % P:
        return None
    if x == 0 and sign:
        return None
    if (x & 1) != sign:
        x = P - x
    return (x, y, 1, x * y % P)


GY = 4 * pow(5, P - 2, P) % P
G = _ed_dec(GY.to_bytes(32, "little"))


def ed_public(seed: bytes) -> bytes:
    h = hashlib.sha512(seed).digest()
    a = int.from_bytes(h[:32], "little")
    a &= (1 << 254) - 8
    a |= 1 << 254
    return _ed_enc(_ed_mul(a, G))


def ed_sign(seed: bytes, msg: bytes) -> bytes:
    h = hashlib.sha512(seed).digest()
    a = int.from_bytes(h[:32], "little")
    a &= (1 << 254) - 8
    a |= 1 << 254
    A = _ed_enc(_ed_mul(a, G))
    r = int.from_bytes(hashlib.sha512(h[32:] + msg).digest(), "little") % L
    R = _ed_enc(_ed_mul(r, G))
    k = int.from_bytes(hashlib.sha512(R + A + msg).digest(), "little") % L
    return R + ((r + k * a) % L).to_bytes(32, "little")


IDENTITY = (1).to_bytes(32, "little")


def _ed_small_order(pt) -> bool:
    return _ed_enc(_ed_mul(8, pt)) == IDENTITY


def ed_verify(pub: bytes, msg: bytes, sig: bytes, strict: bool = True) -> bool:
    """AWS-LC ED25519_verify: cofactorless, byte comparison of R. With
    `strict` (the Makoto port: ed25519_dalek verify_strict), a small-order
    key or R is refused too; AWS-LC accepts both."""
    if len(pub) != 32 or len(sig) != 64:
        return False
    if sig[63] & 224:
        return False
    s = int.from_bytes(sig[32:], "little")
    if s >= L:
        return False
    A = _ed_dec(pub)
    if A is None:
        return False
    k = int.from_bytes(hashlib.sha512(sig[:32] + pub + msg).digest(), "little") % L
    negA = ((P - A[0]) % P, A[1], A[2], (P - A[3]) % P)
    R = _ed_add(_ed_mul(s, G), _ed_mul(k, negA))
    if _ed_enc(R) != sig[:32]:
        return False
    if strict and (_ed_small_order(A) or _ed_small_order(R)):
        return False
    return True


# P-256
PP = 2 ** 256 - 2 ** 224 + 2 ** 192 + 2 ** 96 - 1
PA = PP - 3
PB = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
PN = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
PG = (0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
      0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5)


def _p_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0]:
        if (a[1] + b[1]) % PP == 0:
            return None
        lam = (3 * a[0] * a[0] + PA) * pow(2 * a[1], PP - 2, PP) % PP
    else:
        lam = (b[1] - a[1]) * pow(b[0] - a[0], PP - 2, PP) % PP
    x = (lam * lam - a[0] - b[0]) % PP
    return (x, (lam * (a[0] - x) - a[1]) % PP)


def _p_mul(k, pt):
    q = None
    while k:
        if k & 1:
            q = _p_add(q, pt)
        pt = _p_add(pt, pt)
        k >>= 1
    return q


def p256_point(sec1: bytes):
    """A SEC1 point as AWS-LC parses raw bytes (uncompressed or compressed)."""
    if len(sec1) == 65 and sec1[0] == 4:
        x, y = int.from_bytes(sec1[1:33], "big"), int.from_bytes(sec1[33:], "big")
        if x >= PP or y >= PP or (y * y - x ** 3 - PA * x - PB) % PP:
            return None
        return (x, y)
    if len(sec1) == 33 and sec1[0] in (2, 3):
        x = int.from_bytes(sec1[1:], "big")
        if x >= PP:
            return None
        y2 = (x ** 3 + PA * x + PB) % PP
        y = pow(y2, (PP + 1) // 4, PP)
        if y * y % PP != y2:
            return None
        if (y & 1) != (sec1[0] & 1):
            y = PP - y
        return (x, y)
    return None


def es256_verify(sec1: bytes, msg: bytes, sig: bytes) -> bool:
    Q = p256_point(sec1)
    if Q is None or len(sig) != 64:
        return False
    r, s = int.from_bytes(sig[:32], "big"), int.from_bytes(sig[32:], "big")
    if not (1 <= r < PN and 1 <= s < PN):
        return False
    e = int.from_bytes(hashlib.sha256(msg).digest(), "big")
    w = pow(s, PN - 2, PN)
    X = _p_add(_p_mul(e * w % PN, PG), _p_mul(r * w % PN, Q))
    return X is not None and X[0] % PN == r


def es256_sign(d: int, msg: bytes, high_s=False) -> bytes:
    e = int.from_bytes(hashlib.sha256(msg).digest(), "big")
    while True:
        k = int.from_bytes(os.urandom(32), "big") % PN
        if k == 0:
            continue
        r = _p_mul(k, PG)[0] % PN
        s = pow(k, PN - 2, PN) * (e + r * d) % PN
        if r and s:
            if high_s != (s > PN // 2):
                s = PN - s
            return r.to_bytes(32, "big") + s.to_bytes(32, "big")


def rfc6979_nonce(d: int, digest: bytes) -> int:
    """The ES256 nonce of the port (p256::sign_sha256), which is p256 0.13's:
    RFC 6979 section 3.2 HMAC-DRBG with SHA-256 over int2octets(d) and the
    32 digest bytes *as they are* (rfc6979 0.4: no reduction modulo n, so a
    digest >= n gives a different nonce than strict RFC 6979)."""
    K, V = b"\x00" * 32, b"\x01" * 32
    seed = d.to_bytes(32, "big") + digest
    K = hmac.new(K, V + b"\x00" + seed, hashlib.sha256).digest()
    V = hmac.new(K, V, hashlib.sha256).digest()
    K = hmac.new(K, V + b"\x01" + seed, hashlib.sha256).digest()
    V = hmac.new(K, V, hashlib.sha256).digest()
    while True:
        V = hmac.new(K, V, hashlib.sha256).digest()
        k = int.from_bytes(V, "big")
        if 1 <= k < PN:
            return k
        K = hmac.new(K, V + b"\x00", hashlib.sha256).digest()
        V = hmac.new(K, V, hashlib.sha256).digest()


def es256_sign_rfc6979(d: int, msg: bytes) -> bytes:
    """Deterministic ES256 as the port signs: z = SHA-256(msg) mod n, the
    nonce of `rfc6979_nonce`, s not normalized (p256 0.13 does not)."""
    digest = hashlib.sha256(msg).digest()
    k = rfc6979_nonce(d, digest)
    z = int.from_bytes(digest, "big") % PN
    r = _p_mul(k, PG)[0] % PN
    s = pow(k, PN - 2, PN) * (z + r * d) % PN
    assert r and s
    return r.to_bytes(32, "big") + s.to_bytes(32, "big")


def p256_public(d: int) -> bytes:
    Q = _p_mul(d, PG)
    return b"\x04" + Q[0].to_bytes(32, "big") + Q[1].to_bytes(32, "big")


# RSA
RSA_PREFIX = bytes.fromhex("3031300d060960864801650304020105000420")


def rsa_key_ok(n: bytes, e: bytes) -> bool:
    """aws-lc-rs components rule with the Makoto 4096-bit cap applied."""
    if not n or n[0] == 0 or not e or e[0] == 0:
        return False
    nv, ev = int.from_bytes(n, "big"), int.from_bytes(e, "big")
    if nv % 2 == 0 or ev % 2 == 0 or ev.bit_length() < 2 or ev.bit_length() > 33:
        return False
    return 2048 <= nv.bit_length() <= 4096


def rs256_verify(n: bytes, e: bytes, msg: bytes, sig: bytes) -> bool:
    if not rsa_key_ok(n, e) or len(sig) != len(n):
        return False
    nv, s = int.from_bytes(n, "big"), int.from_bytes(sig, "big")
    if s >= nv:
        return False
    k = len(n)
    m = pow(s, int.from_bytes(e, "big"), nv).to_bytes(k, "big")
    em = b"\x00\x01" + b"\xff" * (k - 54) + b"\x00" + RSA_PREFIX + hashlib.sha256(msg).digest()
    return hmac.compare_digest(m, em)


def rs256_sign(n: int, d: int, msg: bytes) -> bytes:
    k = (n.bit_length() + 7) // 8
    em = b"\x00\x01" + b"\xff" * (k - 54) + b"\x00" + RSA_PREFIX + hashlib.sha256(msg).digest()
    return pow(int.from_bytes(em, "big"), d, n).to_bytes(k, "big")


# ------------------------------------------------------------------ decode
def decode(token: bytes, fam: int, key: bytes, exponent: bytes, allowed, v: Validation, now: int,
           strict: bool = True, trace=None):
    """(error, alg) of jsonwebtoken::decode with these settings. `strict`
    selects the Makoto port's Ed25519 rule (small-order key and R refused);
    `trace`, a dict, receives the signature step (`sig`: alg, message,
    signature, verdict) and the claims view (`view`) when they are reached."""
    last = token.rfind(b".")
    if last < 0:
        return INVALID_TOKEN, 0
    prev = token.rfind(b".", 0, last)
    if prev < 0:
        return INVALID_TOKEN, 0
    hb = b64d(token[:prev])
    if hb is None:
        return BASE64, 0
    err, alg, _ = parse_header(hb)
    if err:
        return err, 0
    if alg not in allowed:
        return INVALID_ALGORITHM, alg
    if family(alg) != fam:
        return INVALID_KEY_FORMAT, alg
    if not allowed:
        return MISSING_ALGORITHM, alg
    if any(family(a) != fam for a in allowed):
        return INVALID_ALGORITHM, alg
    if alg not in (ALG_CODE["EdDSA"], ALG_CODE["ES256"], ALG_CODE["RS256"]):
        return UNSUPPORTED, alg
    sig = b64d(token[last + 1:])
    if sig is None:
        return BASE64, alg
    msg = token[:last]
    if alg == ALG_CODE["EdDSA"]:
        good = ed_verify(key, msg, sig, strict)
    elif alg == ALG_CODE["ES256"]:
        good = es256_verify(key, msg, sig)
    else:
        good = rs256_verify(key, exponent, msg, sig)
    if trace is not None:
        trace["sig"] = (alg, msg, sig, good)
    if not good:
        return INVALID_SIGNATURE, alg
    pb = b64d(token[prev + 1:last])
    if pb is None:
        return BASE64, alg
    try:
        root = json_parse(pb)
    except JsonError:
        return JSON, alg
    view = claims_view(root)
    if view is None:
        return JSON, alg
    if trace is not None:
        trace["view"] = view
    return validate(view, v, now), alg
