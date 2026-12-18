"""Reproduce public known answers on the maintainer host, never during a release.

All inputs are deterministic test data. The pure Python post-quantum implementations
are for comparison only. They must never receive secrets or live protocol inputs.
See formal/native/windows/Crypto.md for the pinned reference packages.
"""

import argparse
import hashlib
import json
from pathlib import Path

from argon2.low_level import Type, hash_secret_raw
from Crypto.Cipher import ChaCha20, ChaCha20_Poly1305
from Crypto.Protocol.DH import import_x25519_private_key, key_agreement
from dilithium_py.ml_dsa import ML_DSA_65
from kyber_py.ml_kem import ML_KEM_768
from py_ecc.bls.g2_primitives import G2_to_signature
from py_ecc.bls.hash_to_curve import hash_to_G2
from py_ecc.optimized_bls12_381 import curve_order, multiply


def sample(tag, index, length=32):
    return hashlib.shake_256(f"makoto.public-vector.v1/{tag}/{index}".encode()).digest(length)


def x25519():
    for i in range(8):
        seed = sample("x25519", i)
        private = import_x25519_private_key(seed)
        other = import_x25519_private_key(sample("peer", i)).public_key()
        shared = key_agreement(static_priv=private, static_pub=other, kdf=lambda raw: raw)
        yield dict(seed=seed, peer=other.export_key(format="raw"),
                   public=private.public_key().export_key(format="raw"), shared=shared)


def mlkem():
    for i in range(2):
        seed = sample("ml-kem", i, 64)
        public, private = ML_KEM_768.key_derive(seed)
        shared, ct = ML_KEM_768._encaps_internal(public, sample("encaps", i))
        changed = bytes([ct[0] ^ 1]) + ct[1:]
        rejected = ML_KEM_768.decaps(private, changed)
        if (ML_KEM_768.decaps(private, ct) != shared or shared == rejected
                or rejected != hashlib.shake_256(seed[32:] + changed).digest(32)):
            raise ValueError("reference ML-KEM answers disagree")
        yield dict(seed=seed, public=public, ciphertext=ct, shared=shared, rejected=rejected)


def mldsa():
    for i, (domain_len, size) in enumerate(((0, 0), (255, 65))):
        public, private = ML_DSA_65.key_derive(sample("ml-dsa", i))
        domain = sample("domain", i, domain_len)
        message = sample("signed", i, size)
        signature = ML_DSA_65.sign(private, message, ctx=domain, deterministic=True)
        if not ML_DSA_65.verify(public, message, signature, ctx=domain):
            raise ValueError("reference ML-DSA verification failed")
        yield dict(public=public, domain=domain, message=message, signature=signature)


def chacha():
    for i, size in enumerate((0, 1, 15, 16, 17, 63, 64, 65, 127, 128, 129, 257)):
        key = sample("chacha", i)
        nonce = sample("nonce", i, 12)
        message = sample("plain", i, size)
        aad = sample("aad", i, (0, 15, 16, 17)[i % 4])
        cipher = ChaCha20_Poly1305.new(key=key, nonce=nonce)
        cipher.update(aad)
        body, tag = cipher.encrypt_and_digest(message)
        blocks = ChaCha20.new(key=key, nonce=nonce).encrypt(bytes(128))
        if bytes(x ^ y for x, y in zip(message, blocks[64:])) != body[:64]:
            raise ValueError("reference ChaCha stream and AEAD disagree")
        yield dict(key=key, nonce=nonce, message=message, aad=aad, sealed=body + tag, blocks=blocks)


def argon():
    for i, (memory, time, lanes) in enumerate(((8, 1, 1), (17, 2, 2), (47, 1, 3), (64, 3, 4))):
        password = sample("password", i, (0, 1, 32, 129)[i])
        salt = sample("salt", i, 8 + i)
        tag = hash_secret_raw(password, salt, time, memory, lanes, 32, Type.ID, version=19)
        yield dict(password=password, salt=salt, memory=memory, time=time, lanes=lanes, tag=tag)


def bls():
    for i, scalar in enumerate((2, 257, curve_order - 1, 2**248 + 1)):
        message = sample("bls", i, (0, 7, 64, 129)[i])
        dst = b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_AUG_" + bytes([i])
        aug = sample("aug", i, (0, 3, 48, 255)[i])
        point = hash_to_G2(aug + message, dst, hashlib.sha256)
        yield dict(scalar=scalar.to_bytes(32, "little"), message=message, dst=dst, aug=aug,
                   signature=G2_to_signature(multiply(point, scalar)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the checked-in reference vectors")
    args = parser.parse_args()
    groups = {fn.__name__: list(fn()) for fn in (x25519, mlkem, mldsa, chacha, argon, bls)}
    raw = (json.dumps(groups, default=bytes.hex, indent=2) + "\n").encode()
    path = Path(__file__).with_name("vectors.json")
    if args.write:
        path.write_bytes(raw)
    elif path.read_bytes() != raw:
        raise SystemExit("Windows crypto vectors differ")
    print(f"{sum(map(len, groups.values()))} public vectors, SHA256 {hashlib.sha256(raw).hexdigest()}")
