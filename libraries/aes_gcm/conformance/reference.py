"""Independent AES-GCM reference in pure Python (standard library only).

AES follows FIPS 197 directly: the S-box is derived at import time from the
multiplicative inverse in GF(2^8) and the affine map, not typed in. GHASH is
the bit-serial multiplication of SP 800-38D Algorithm 1 over Python integers.
Arbitrary IV lengths are supported (SP 800-38D section 7.1) so that every
McGrew-Viega AES-256 case can validate this file. Not constant time: test use only.
"""


def _xtime(a):
    return ((a << 1) ^ (0x1B if a & 0x80 else 0)) & 0xFF


def _gmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a = _xtime(a)
        b >>= 1
    return r


def _sbox_entry(x):
    inv = 0
    if x:
        inv = 1
        for _ in range(254):  # x^254 = x^-1 in GF(2^8)
            inv = _gmul(inv, x)
    s = inv
    for i in range(1, 5):
        s ^= ((inv << i) | (inv >> (8 - i))) & 0xFF
    return s ^ 0x63


_SBOX = [_sbox_entry(x) for x in range(256)]


def expand_key(key):
    n = len(key)
    if n not in (16, 24, 32):
        raise ValueError("AES key must be 16, 24 or 32 bytes")
    rounds = n // 4 + 6
    w = list(key)
    rcon = 1
    while len(w) < 16 * (rounds + 1):
        t = w[-4:]
        if len(w) % n == 0:
            t = [_SBOX[v] for v in t[1:] + t[:1]]
            t[0] ^= rcon
            rcon = _xtime(rcon)
        elif n == 32 and len(w) % n == 16:
            t = [_SBOX[v] for v in t]
        w += [w[len(w) - n + i] ^ t[i] for i in range(4)]
    return [w[16 * r:16 * r + 16] for r in range(rounds + 1)]


def encrypt_block(round_keys, block):
    s = [b ^ k for b, k in zip(block, round_keys[0])]
    last = len(round_keys) - 1
    for r in range(1, last + 1):
        # SubBytes and ShiftRows (column-major state, byte i = row i % 4, column i // 4).
        s = [_SBOX[s[4 * ((i // 4 + i % 4) % 4) + i % 4]] for i in range(16)]
        if r != last:
            m = []
            for c in range(4):
                a = s[4 * c:4 * c + 4]
                for row in range(4):
                    m.append(_gmul(a[row], 2) ^ _gmul(a[(row + 1) % 4], 3) ^ a[(row + 2) % 4] ^ a[(row + 3) % 4])
            s = m
        s = [b ^ k for b, k in zip(s, round_keys[r])]
    return bytes(s)


_R = 0xE1 << 120


def _gf_mul(x, y):
    z = 0
    v = y
    for i in range(127, -1, -1):
        if (x >> i) & 1:
            z ^= v
        v = (v >> 1) ^ _R if v & 1 else v >> 1
    return z


def ghash(h, data):
    hi = int.from_bytes(h, "big")
    y = 0
    for i in range(0, len(data), 16):
        y = _gf_mul(y ^ int.from_bytes(data[i:i + 16], "big"), hi)
    return y.to_bytes(16, "big")


def _pad(b):
    return b + bytes(-len(b) % 16)


def _inc32(block):
    c = (int.from_bytes(block[12:], "big") + 1) & 0xFFFFFFFF
    return block[:12] + c.to_bytes(4, "big")


def _gctr(round_keys, icb, data):
    out = bytearray()
    cb = icb
    for i in range(0, len(data), 16):
        ks = encrypt_block(round_keys, cb)
        out += bytes(a ^ b for a, b in zip(data[i:i + 16], ks))
        cb = _inc32(cb)
    return bytes(out)


def _j0(round_keys, h, iv):
    if len(iv) == 12:
        return iv + b"\x00\x00\x00\x01"
    return ghash(h, _pad(iv) + bytes(8) + (8 * len(iv)).to_bytes(8, "big"))


def _tag(round_keys, h, j0, aad, ciphertext):
    s = ghash(h, _pad(aad) + _pad(ciphertext) + (8 * len(aad)).to_bytes(8, "big") + (8 * len(ciphertext)).to_bytes(8, "big"))
    return bytes(a ^ b for a, b in zip(s, encrypt_block(round_keys, j0)))


def seal(key, iv, aad, plaintext):
    """Return ciphertext || tag."""
    rk = expand_key(key)
    h = encrypt_block(rk, bytes(16))
    j0 = _j0(rk, h, iv)
    c = _gctr(rk, _inc32(j0), plaintext)
    return c + _tag(rk, h, j0, aad, c)


def open_(key, iv, aad, sealed):
    """Return the plaintext, or None when the tag does not verify."""
    if len(sealed) < 16:
        return None
    rk = expand_key(key)
    h = encrypt_block(rk, bytes(16))
    j0 = _j0(rk, h, iv)
    c, t = sealed[:-16], sealed[-16:]
    if _tag(rk, h, j0, aad, c) != t:
        return None
    return _gctr(rk, _inc32(j0), c)
