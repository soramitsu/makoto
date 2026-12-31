"""Cross-check streaming digests, wire conversions and marked Merkle roots on linked callers."""
import argparse
import hashlib
from pathlib import Path
import struct

if __package__:
    from .check import run_comparisons
else:
    from check import run_comparisons
from libraries.studies.qualification import require
from report import inventory


def permutation(lanes, rounds):
    """Compute Keccak-p with generated round constants and triangular rotation offsets."""
    def rol(x, count):
        return ((x << count) | (x >> (64 - count))) & (2**64 - 1)

    lfsr = 1
    for index in range(24):
        rc = 0
        for j in range(7):
            if lfsr & 1:
                rc ^= 1 << (2**j - 1)
            lfsr = ((lfsr << 1) ^ (0x71 if lfsr & 128 else 0)) & 255
        if index < 24 - rounds:
            continue
        parity = [a ^ b ^ c ^ d ^ e for a, b, c, d, e in zip(*[lanes[k:k+5] for k in range(0, 25, 5)])]
        delta = [parity[x-1] ^ rol(parity[(x+1) % 5], 1) for x in range(5)]
        theta = [value ^ delta[i % 5] for i, value in enumerate(lanes)]
        rotated = [theta[0]] + [0] * 24
        x, y = 1, 0
        for t in range(24):
            value = theta[5*y + x]
            x, y = y, (2*x + 3*y) % 5
            rotated[5*y + x] = rol(value, (t+1)*(t+2)//2 % 64)
        lanes = []
        for y in range(5):
            row = rotated[5*y:5*y+5]
            lanes.extend(a ^ (~b & c) for a, b, c in zip(row, row[1:]+row[:1], row[2:]+row[:2]))
        lanes[0] ^= rc
    return lanes


def keccak256(data, suffix=1):
    padded = bytearray(data + bytes([suffix]))
    padded.extend(bytes(-len(padded) % 136))
    padded[-1] |= 128
    state = [0] * 25
    for i in range(0, len(padded), 136):
        block = struct.unpack_from("<17Q", padded, i)
        state[:17] = [x ^ y for x, y in zip(state, block)]
        state = permutation(state, 24)
    return struct.pack("<4Q", *state[:4])


def digest_cases():
    for tag, (name, rate) in enumerate([
        ("sha3_224", 144), ("sha3_256", 136), ("sha3_384", 104), ("sha3_512", 72),
        ("keccak256", 136), ("shake_128", 168), ("shake_256", 136),
    ]):
        for n in [0, 1, rate-1, rate, rate+1, 2*rate-1, 2*rate, 2*rate+1]:
            data = bytes((i * 43 + 11) % 256 for i in range(n))
            if name == "keccak256":
                require(keccak256(data, 6) == hashlib.sha3_256(data).digest(), "Bad permutation oracle")
                digest = keccak256(data)
            elif name.startswith("shake"):
                digest = hashlib.new(name, data).digest(2*rate + 1)
            else:
                digest = hashlib.new(name, data).digest()
            yield f"digest {tag} {rate} {data.hex() or '-'} {digest.hex()}"


def keccak_cases():
    """Exercise every round count on distinct low-bit, high-bit and mixed lane patterns."""
    lanes = struct.Struct("<25Q")
    states = [
        [i * 0x1020304050607 for i in range(25)],
        [0] * 25,
        [2**64 - 1] * 25,
        [1 << (i * 29 % 64) for i in range(25)],
        list(lanes.unpack(hashlib.shake_256(b"Makoto Keccak-p verification").digest(lanes.size))),
    ]
    require(len(set(map(tuple, states))) == 5, "Expected five distinct Keccak inputs")
    for state in states:
        source = lanes.pack(*state).hex()
        for rounds in range(25):
            result = lanes.pack(*permutation(state, rounds)).hex()
            yield f"keccak {rounds} {source} {result}"


def marked(raw):
    h = hashlib.blake2b(raw, digest_size=32).digest()
    return h[:-1] + bytes([h[-1] | 1])


def merkle_cases():
    leaves = []
    for n, length in enumerate([*range(1, 130, 2), 0, 128, 256]):
        data = hashlib.shake_128(bytes([n])).digest(length)
        digest = marked(data)
        leaves.append(marked(b"iroha:merkle:leaf:v1\0" + digest))
        # Reduce whole levels, promoting the final unpaired node unchanged.
        current = leaves
        while len(current) > 1:
            current = [marked(b"iroha:merkle:internal:v1\0" + current[i] + current[i+1])
                       if i+1 < len(current) else current[i] for i in range(0, len(current), 2)]
        yield f"leaf {data.hex() or '-'} {digest.hex()} {current[0].hex()}"


def kem_cases():
    for tag, size in enumerate([800, 1184, 1568]):
        # Synthetic format fixtures. They need no generated key material.
        coeffs = bytearray(size - 32)
        coeffs[:3] = (3328 + (3328 << 12)).to_bytes(3, "little")
        public = bytes(coeffs) + bytes(range(32))
        digest = hashlib.sha3_256(public).digest()
        expanded = bytes(coeffs) + public + digest + bytes([1]) * 32
        # Rehash each malformed embedded key to isolate canonical field decoding.
        hashes = []
        for pos, mask in [(0, 1), (1, 16)]:
            bad = bytearray(public)
            bad[pos] |= mask
            hashes.append(hashlib.sha3_256(bad).hexdigest())
        yield f"kem {tag} {public.hex()} {expanded.hex()} {hashes[0]} {hashes[1]}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with streams.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name in ("iroha", "iroha_p2p"), "Expected a client or peer trial")
    print(f"Source tree {tree}", flush=True)
    lines = [*digest_cases(), *keccak_cases(), *merkle_cases()]
    expected = {
        "sm4_ccm::aad_prefix": 12, "sm4_ccm::start": 28,
        "sm4_ccm::verify_tag": 175, "sm4_gcm::verify_tag": 37,
        "hex::decode": 519, "hex::encode": 6,
        "iroha_hash::hash_bytes": 68, "iroha_hash::hash_range": 204,
        "iroha_merkle::append": 136, "iroha_merkle::empty": 1, "iroha_merkle::root": 68,
        "keccak::f1600": 5, "keccak::p1600": 135,
        "sha3::digest": 56, "sha3::finalize": 136, "sha3::new": 56,
        "sha3::read": 80, "sha3::reader": 56, "sha3::update_range": 224,
    }
    if name == "iroha_p2p":
        lines.extend(kem_cases())
        expected.update({
            "soranet_kem::ciphertext": 21, "soranet_kem::key_pair": 6,
            "soranet_kem::public_key": 27, "soranet_kem::secret_key": 45,
        })
    data = ("\n".join(lines) + "\n").encode()
    run_comparisons("streams", args.driver, source / name, tree, data, expected,
                    cases=(20, 70) if name == "iroha_p2p" else (19, 60))


if __name__ == "__main__":
    main()
