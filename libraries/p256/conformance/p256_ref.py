"""Pure-Python P-256 reference used by the conformance harness.

Big-integer arithmetic only (no third-party modules). It checks the projective
formulas the Makoto code uses, derives the Montgomery constants written into
src/p256.mkt, and implements ECDSA and RFC 6979 as a second reference beside
the openssl CLI.
"""

import hashlib
import hmac

P = 2**256 - 2**224 + 2**192 + 2**96 - 1
N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
A = P - 3
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
GX = 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
GY = 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5
G = (GX, GY)
R256 = 2**256


def inv(a, m):
    return pow(a, -1, m)


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


def affine_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 + A) * inv(2 * y1, P) % P
    else:
        lam = (y2 - y1) * inv(x2 - x1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def scalar_mult(k, pt):
    acc = None
    add = pt
    while k:
        if k & 1:
            acc = affine_add(acc, add)
        add = affine_add(add, add)
        k >>= 1
    return acc


# Jacobian-free projective arithmetic: Renes, Costello and Batina 2015,
# algorithms 4 (addition) and 6 (doubling) for a = -3, exactly as written in
# the Makoto source. Coordinates are plain residues here.
def rcb_add(p1, p2):
    x1, y1, z1 = p1
    x2, y2, z2 = p2
    f = lambda v: v % P
    xx = f(x1 * x2)
    yy = f(y1 * y2)
    zz = f(z1 * z2)
    xy_pairs = f(f((x1 + y1) * (x2 + y2)) - (xx + yy))
    yz_pairs = f(f((y1 + z1) * (y2 + z2)) - (yy + zz))
    xz_pairs = f(f((x1 + z1) * (x2 + z2)) - (xx + zz))
    bzz_part = f(xz_pairs - B * zz)
    bzz3_part = f(bzz_part + bzz_part + bzz_part)
    yy_m_bzz3 = f(yy - bzz3_part)
    yy_p_bzz3 = f(yy + bzz3_part)
    zz3 = f(zz + zz + zz)
    bxz_part = f(B * xz_pairs - (zz3 + xx))
    bxz3_part = f(bxz_part + bxz_part + bxz_part)
    xx3_m_zz3 = f(xx + xx + xx - zz3)
    x3 = f(yy_p_bzz3 * xy_pairs - yz_pairs * bxz3_part)
    y3 = f(yy_p_bzz3 * yy_m_bzz3 + xx3_m_zz3 * bxz3_part)
    z3 = f(yy_m_bzz3 * yz_pairs + xy_pairs * xx3_m_zz3)
    return (x3, y3, z3)


def rcb_double(p1):
    x, y, z = p1
    f = lambda v: v % P
    xx = f(x * x)
    yy = f(y * y)
    zz = f(z * z)
    xy2 = f(2 * x * y)
    xz2 = f(2 * x * z)
    bzz_part = f(B * zz - xz2)
    bzz3_part = f(3 * bzz_part)
    yy_m_bzz3 = f(yy - bzz3_part)
    yy_p_bzz3 = f(yy + bzz3_part)
    y_frag = f(yy_p_bzz3 * yy_m_bzz3)
    x_frag = f(yy_m_bzz3 * xy2)
    zz3 = f(3 * zz)
    bxz2_part = f(B * xz2 - (zz3 + xx))
    bxz6_part = f(3 * bxz2_part)
    xx3_m_zz3 = f(3 * xx - zz3)
    y3 = f(y_frag + xx3_m_zz3 * bxz6_part)
    yz2 = f(2 * y * z)
    x3 = f(x_frag - bxz6_part * yz2)
    z3 = f(4 * yz2 * yy)
    return (x3, y3, z3)


def to_affine(pp):
    x, y, z = pp
    if z % P == 0:
        return None
    zi = inv(z, P)
    return (x * zi % P, y * zi % P)


def from_affine(pt):
    if pt is None:
        return (0, 1, 0)
    return (pt[0], pt[1], 1)


def sqrt_mod_p(a):
    y = pow(a, (P + 1) // 4, P)
    return y if y * y % P == a % P else None


def decompress(x, odd):
    y = sqrt_mod_p((x * x * x + A * x + B) % P)
    if y is None:
        return None
    if (y & 1) != odd:
        y = P - y
    return (x, y)


def sec1_decode(data):
    if len(data) == 65 and data[0] == 4:
        x = int.from_bytes(data[1:33], "big")
        y = int.from_bytes(data[33:], "big")
        if x >= P or y >= P or not on_curve((x, y)):
            return None
        return (x, y)
    if len(data) == 33 and data[0] in (2, 3):
        x = int.from_bytes(data[1:], "big")
        if x >= P:
            return None
        return decompress(x, data[0] & 1)
    return None


def sec1_uncompressed(pt):
    return b"\x04" + pt[0].to_bytes(32, "big") + pt[1].to_bytes(32, "big")


def sec1_compressed(pt):
    return bytes([2 | (pt[1] & 1)]) + pt[0].to_bytes(32, "big")


def verify(pub, digest, r, s, low_s=False):
    q = sec1_decode(pub)
    if q is None:
        return False
    if not (1 <= r < N and 1 <= s < N):
        return False
    if low_s and s > N // 2:
        return False
    z = int.from_bytes(digest, "big") % N
    w = inv(s, N)
    pt = affine_add(scalar_mult(z * w % N, G), scalar_mult(r * w % N, q))
    if pt is None:
        return False
    return pt[0] % N == r


def sign(d, digest, k):
    """ecdsa 0.16.9 `hazmat::sign_prehashed` for P-256 with z = `bits2field(digest)`:
    the 32 digest bytes, reduced modulo n only here (`Scalar::reduce_bytes`)."""
    if not (1 <= d < N and 1 <= k < N):
        return None                         # SecretKey / Scalar::from_repr refuse these
    z = int.from_bytes(digest, "big") % N   # <Scalar as Reduce<U256>>::reduce_bytes(z)
    k_inv = inv(k, N)                       # k.invert()
    pt = scalar_mult(k, G)                  # ProjectivePoint::mul_by_generator(k).to_affine()
    r = pt[0] % N                           # Scalar::reduce_bytes(&R.x())
    s = k_inv * (z + r * d) % N             # k_inv * (z + (r * d))
    if r == 0 or s == 0:                    # Signature::from_scalars(r, s)? refuses zeros
        return None
    return (r, s)


class HmacDrbg:
    """rfc6979 0.4.0 `HmacDrbg<Sha256>`, transcribed from src/lib.rs."""

    def __init__(self, entropy_input, nonce, additional_data):
        # let mut k = SimpleHmac::new(&Default::default()); v = [0x01; 32]
        self.k = b"\x00" * 32
        self.v = b"\x01" * 32
        for i in (0, 1):                    # for i in 0..=1
            # k.update(&v); k.update(&[i]); k.update(entropy_input); k.update(nonce);
            # k.update(additional_data); k = SimpleHmac::new_from_slice(&k.finalize())
            self.k = hmac.new(self.k, self.v + bytes([i]) + entropy_input + nonce + additional_data,
                              hashlib.sha256).digest()
            # k.update(&v); v = k.finalize_reset()
            self.v = hmac.new(self.k, self.v, hashlib.sha256).digest()

    def fill_bytes(self, length):
        out = b""
        while len(out) < length:            # for out_chunk in out.chunks_mut(v.len())
            self.v = hmac.new(self.k, self.v, hashlib.sha256).digest()
            out += self.v[: length - len(out)]
        # k.update(&v); k.update(&[0x00]); k = new_from_slice(&k.finalize_reset())
        self.k = hmac.new(self.k, self.v + b"\x00", hashlib.sha256).digest()
        # k.update(&v); v = k.finalize_reset()
        self.v = hmac.new(self.k, self.v, hashlib.sha256).digest()
        return out


def rfc6979_k(d, digest):
    """The nonce p256 0.13.2 uses: ecdsa 0.16.9 `SigningKey::sign_prehash` ->
    `bits2field` (32 bytes copied, not reduced) -> `try_sign_prehashed_rfc6979(&z, &[])` ->
    rfc6979 0.4.0 `generate_k(x = d.to_repr(), n, h = z, data = [])`."""
    x = d.to_bytes(32, "big")
    h = bytes(digest)                       # bits2field: equal length, copied as is
    assert len(h) == 32
    drbg = HmacDrbg(x, h, b"")              # HmacDrbg::<D>::new(x, h, data)
    n_bytes = N.to_bytes(32, "big")
    while True:                             # loop {
        k = drbg.fill_bytes(32)             #   hmac_drbg.fill_bytes(&mut k)
        # !ct_eq(k, 0) & ct_lt(k, n): big-endian byte strings compare as integers
        if k != bytes(32) and k < n_bytes:
            return int.from_bytes(k, "big")


def rfc6979_k_strict(d, digest):
    """Strict RFC 6979 section 3.2 (bits2octets reduces the digest modulo n), as rfc6979
    0.6 / p256 0.14 do. Differs from `rfc6979_k` exactly when the digest is >= n."""
    return rfc6979_k(d, (int.from_bytes(digest, "big") % N).to_bytes(32, "big"))


def der_integer(v):
    raw = v.to_bytes(32, "big").lstrip(b"\x00") or b"\x00"
    if raw[0] & 0x80:
        raw = b"\x00" + raw
    return b"\x02" + bytes([len(raw)]) + raw


def der_signature(r, s):
    body = der_integer(r) + der_integer(s)
    return b"\x30" + bytes([len(body)]) + body


def der_parse(data):
    """Strict DER as the Makoto parser defines it; returns (r, s) or None."""
    if len(data) < 8 or len(data) > 72 or data[0] != 0x30 or data[1] != len(data) - 2:
        return None
    pos = 2
    out = []
    for _ in range(2):
        if pos + 2 > len(data) or data[pos] != 2:
            return None
        ln = data[pos + 1]
        if ln == 0 or ln > 33 or pos + 2 + ln > len(data):
            return None
        body = data[pos + 2 : pos + 2 + ln]
        if body[0] & 0x80:
            return None
        if ln > 1 and body[0] == 0 and not (body[1] & 0x80):
            return None
        if ln == 33 and body[0] != 0:
            return None
        out.append(int.from_bytes(body, "big"))
        pos += 2 + ln
    if pos != len(data):
        return None
    return tuple(out)


def limbs(v):
    return [(v >> (64 * i)) & (2**64 - 1) for i in range(4)]


def constants():
    """Montgomery constants for src/p256.mkt."""
    out = {}
    out["P"] = limbs(P)
    out["N"] = limbs(N)
    out["P_INV"] = (-inv(P, 2**64)) % 2**64
    out["N_INV"] = (-inv(N, 2**64)) % 2**64
    out["P_R2"] = limbs(R256 * R256 % P)
    out["N_R2"] = limbs(R256 * R256 % N)
    out["P_ONE"] = limbs(R256 % P)
    out["N_ONE"] = limbs(R256 % N)
    out["B_MONT"] = limbs(B * R256 % P)
    out["GX_MONT"] = limbs(GX * R256 % P)
    out["GY_MONT"] = limbs(GY * R256 % P)
    out["N_HALF"] = limbs(N // 2)
    out["P_MINUS_N"] = limbs(P - N)
    return out


def self_test(rounds=200):
    import random

    rng = random.Random(6979)
    assert on_curve(G)
    assert scalar_mult(N, G) is None
    pts = [scalar_mult(rng.randrange(1, N), G) for _ in range(12)]
    pts.append(G)
    for i in range(rounds):
        a = rng.choice(pts)
        b = rng.choice(pts + [None])
        case = rng.randrange(4)
        if case == 1:
            b = a
        elif case == 2 and a is not None:
            b = (a[0], P - a[1])
        za, zb = rng.randrange(1, P), rng.randrange(1, P)
        pa = tuple(c * za % P for c in from_affine(a))
        pb = tuple(c * zb % P for c in from_affine(b))
        assert to_affine(rcb_add(pa, pb)) == affine_add(a, b), (i, case)
        assert to_affine(rcb_double(pa)) == affine_add(a, a)
    assert to_affine(rcb_add((0, 1, 0), (0, 5, 0))) is None
    assert to_affine(rcb_double((0, 1, 0))) is None
    # RFC 6979 A.2.5 (digest < n): both nonce models give the published k
    a25 = 0xC9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721
    h = hashlib.sha256(b"sample").digest()
    k_a25 = 0xA6E3C57DD01ABE90086538398355DD4C3B17AA873382B0F24D6129493D8AAD60
    assert rfc6979_k(a25, h) == k_a25 == rfc6979_k_strict(a25, h)
    # digest >= n: the two models differ, and agree after reducing the digest
    hn = (N + 1).to_bytes(32, "big")
    assert rfc6979_k(a25, hn) != rfc6979_k_strict(a25, hn)
    assert rfc6979_k_strict(a25, hn) == rfc6979_k(a25, (1).to_bytes(32, "big"))
    print("p256_ref self test passed")


if __name__ == "__main__":
    self_test()
    for k, v in constants().items():
        if isinstance(v, list):
            print(k, "[" + ", ".join("0x%016x" % w for w in v) + "]")
        else:
            print(k, "0x%016x" % v)
