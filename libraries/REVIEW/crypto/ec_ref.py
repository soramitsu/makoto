"""Small P-256 reference for the review probes (Python big integers, affine points).

Independent of libraries/p256/conformance/p256_ref.py. Includes two RFC 6979 nonce
models: `nonce_rfc6979` (RFC 6979 section 3.2 exactly: h1 goes through bits2octets,
i.e. is reduced modulo n) and `nonce_rfc6979_crate_0_4` (the `rfc6979` 0.4.0 crate as
called by ecdsa 0.16.9 / p256 0.13: `HmacDrbg::new(x, h, data)` with the unreduced
digest, see ~/.cargo/registry/src/*/rfc6979-0.4.0/src/lib.rs and
ecdsa-0.16.9/src/signing.rs `sign_prehash` -> `bits2field` (no reduction)).
"""
import hashlib
import hmac

p = 2**256 - 2**224 + 2**192 + 2**96 - 1
n = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
a = p - 3
b = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
G = (0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
     0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5)


def on_curve(P):
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def mul(k, P):
    R = None
    for bit in bin(k)[2:] if k > 0 else "":
        R = add(R, R)
        if bit == "1":
            R = add(R, P)
    return R


def i2b(v, size=32):
    return v.to_bytes(size, "big")


def b2i(bs):
    return int.from_bytes(bs, "big")


def enc_point(P):
    return b"\x04" + i2b(P[0]) + i2b(P[1])


def verify(Q, digest, r, s):
    if not (1 <= r < n and 1 <= s < n):
        return False
    z = b2i(digest) % n
    w = pow(s, -1, n)
    R = add(mul(z * w % n, G), mul(r * w % n, Q))
    return R is not None and R[0] % n == r


# Jacobian coordinates (a = -3), Shamir's trick: same answers as `verify`, ~30x faster.
def _jdbl(P):
    X, Y, Z = P
    if Z == 0 or Y == 0:
        return (1, 1, 0)
    YY = Y * Y % p
    S = 4 * X * YY % p
    ZZ = Z * Z % p
    M = 3 * (X - ZZ) * (X + ZZ) % p
    X3 = (M * M - 2 * S) % p
    return (X3, (M * (S - X3) - 8 * YY * YY) % p, 2 * Y * Z % p)


def _jadd(P, Q):
    if P[2] == 0:
        return Q
    if Q[2] == 0:
        return P
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    Z1Z1, Z2Z2 = Z1 * Z1 % p, Z2 * Z2 % p
    U1, U2 = X1 * Z2Z2 % p, X2 * Z1Z1 % p
    S1, S2 = Y1 * Z2 * Z2Z2 % p, Y2 * Z1 * Z1Z1 % p
    H, Rr = (U2 - U1) % p, (S2 - S1) % p
    if H == 0:
        return _jdbl(P) if Rr == 0 else (1, 1, 0)
    HH = H * H % p
    HHH = H * HH % p
    V = U1 * HH % p
    X3 = (Rr * Rr - HHH - 2 * V) % p
    return (X3, (Rr * (V - X3) - S1 * HHH) % p, Z1 * Z2 * H % p)


def verify_fast(Q, digest, r, s):
    if not (1 <= r < n and 1 <= s < n):
        return False
    z = b2i(digest) % n
    w = pow(s, -1, n)
    u1, u2 = z * w % n, r * w % n
    Gj, Qj = (G[0], G[1], 1), (Q[0], Q[1], 1)
    GQ = _jadd(Gj, Qj)
    R = (1, 1, 0)
    for i in range(max(u1.bit_length(), u2.bit_length()) - 1, -1, -1):
        R = _jdbl(R)
        b1, b2 = (u1 >> i) & 1, (u2 >> i) & 1
        if b1 and b2:
            R = _jadd(R, GQ)
        elif b1:
            R = _jadd(R, Gj)
        elif b2:
            R = _jadd(R, Qj)
    if R[2] == 0:
        return False
    zinv = pow(R[2], -1, p)
    return R[0] * zinv * zinv % p % n == r


def sign_with_k(d, digest, k):
    R = mul(k, G)
    r = R[0] % n
    z = b2i(digest) % n
    s = pow(k, -1, n) * (z + r * d) % n
    return r, s


def _hmac(k, m):
    return hmac.new(k, m, hashlib.sha256).digest()


def _drbg_nonce(x, h):
    v, k = b"\x01" * 32, b"\x00" * 32
    k = _hmac(k, v + b"\x00" + x + h)
    v = _hmac(k, v)
    k = _hmac(k, v + b"\x01" + x + h)
    v = _hmac(k, v)
    while True:
        v = _hmac(k, v)
        cand = b2i(v)
        if 1 <= cand < n:
            return cand
        k = _hmac(k, v + b"\x00")
        v = _hmac(k, v)


def nonce_rfc6979(d, digest):
    """RFC 6979 3.2 with qlen = hlen = 256: h1 is bits2octets(H(m)) = H(m) mod n."""
    return _drbg_nonce(i2b(d), i2b(b2i(digest) % n))


def nonce_rfc6979_crate_0_4(d, digest):
    """rfc6979 0.4.0 generate_k as called by ecdsa 0.16.9: the digest is used as is."""
    return _drbg_nonce(i2b(d), digest)


# --- strict DER for ECDSA-Sig-Value ------------------------------------------------

def der_int(v):
    body = v.to_bytes(max(1, (v.bit_length() + 7) // 8), "big")
    if body[0] & 0x80:
        body = b"\x00" + body
    return b"\x02" + bytes([len(body)]) + body


def der_sig(r, s):
    body = der_int(r) + der_int(s)
    return b"\x30" + bytes([len(body)]) + body


def strict_der_parse(sig):
    """X.690 DER, short or long definite lengths (long form only when needed), two
    non-negative minimal INTEGERs, nothing trailing. Returns (r, s) or None."""
    def length(buf, i):
        if i >= len(buf):
            return None
        l0 = buf[i]
        if l0 < 0x80:
            return l0, i + 1
        k = l0 & 0x7F
        if k == 0 or k > 4 or i + 1 + k > len(buf):
            return None
        v = int.from_bytes(buf[i + 1:i + 1 + k], "big")
        if buf[i + 1] == 0 or v < 0x80:
            return None
        return v, i + 1 + k

    def integer(buf, i):
        if i >= len(buf) or buf[i] != 0x02:
            return None
        L = length(buf, i + 1)
        if L is None:
            return None
        ln, j = L
        if ln == 0 or j + ln > len(buf):
            return None
        body = buf[j:j + ln]
        if body[0] & 0x80:
            return None
        if ln > 1 and body[0] == 0 and not (body[1] & 0x80):
            return None
        return int.from_bytes(body, "big"), j + ln

    if not sig or sig[0] != 0x30:
        return None
    L = length(sig, 1)
    if L is None:
        return None
    ln, j = L
    if j + ln != len(sig):
        return None
    R = integer(sig, j)
    if R is None:
        return None
    r, j = R
    S = integer(sig, j)
    if S is None:
        return None
    s, j = S
    if j != len(sig):
        return None
    return r, s
