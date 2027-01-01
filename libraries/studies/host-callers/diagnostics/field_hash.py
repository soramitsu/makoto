"""Check linked GHASH and POLYVAL results against the pinned RustCrypto vector streams."""
import argparse
from hashlib import sha256
from pathlib import Path

if __package__:
    from .check import run_comparisons
else:
    from check import run_comparisons
from libraries.studies.qualification import require
from report import inventory

# SHA-256 of the recorded output of RustCrypto GHASH 0.6.0 and POLYVAL 0.7.3 for
# these cases. vector_data() must reproduce both digests by its own arithmetic.
GHASH = "494a1d6af2c96a04ce3b64721067b4ffe4b41b9e04ca854f420cd8fd3afe41fe"
POLYVAL = "616eca78033a8db473c71b85f6635b0d0334ed6baa0ac9a0bdb9754f6b48653c"


def multiply(a, b, polynomial):
    product = 0
    while b:
        if b & 1:
            product ^= a
        a <<= 1
        b >>= 1
    while product.bit_length() > 128:
        product ^= polynomial << (product.bit_length() - 129)
    return product


def vector_data():
    # POLYVAL's dot product scales multiplication by the inverse of x^128.
    g = (1 << 128) | 0x87
    p = (1 << 128) | (1 << 127) | (1 << 126) | (1 << 121) | 1
    inverse = 1
    for _ in range(128):
        inverse = (inverse ^ (p if inverse & 1 else 0)) >> 1

    def reverse(value):
        return int(f"{value:0128b}"[::-1], 2)

    def stream(rows):
        text = "".join(" ".join(map(str, row)) + "\n" for row in rows)
        return sha256(text.encode()).hexdigest()

    ghash, polyval = [], []
    for case in range(384):
        key = bytes((j * 19 + case + 149) % 256 for j in range(16))
        block = bytes((j * 59 + case + 73) % 256 for j in range(16))
        if case < 128:
            key = (1 << case).to_bytes(16, "little")
        elif case < 256:
            block = (1 << (case - 128)).to_bytes(16, "little")
        chunks = [block]
        if case >= 256:
            data = bytes((j * 37 + case * 71 + 109) % 256 for j in range(81))
            split = case - 256
            for segment in (data[3:3 + split % 66], data[7:7 + split * 7 % 66]):
                chunks.extend(segment[i:i+16].ljust(16, b"\0") for i in range(0, len(segment), 16))
            chunks.append(block)
        kg = reverse(int.from_bytes(key, "big"))
        raw = int.from_bytes(key, "little")
        kp = multiply(raw, inverse, p)
        a = b = 0
        for chunk in chunks:
            a = multiply(a ^ reverse(int.from_bytes(chunk, "big")), kg, g)
            b = multiply(b ^ int.from_bytes(chunk, "little"), kp, p)
        ghash.append(reverse(a).to_bytes(16, "big"))
        polyval.append(b.to_bytes(16, "little") + multiply(raw, 2, p).to_bytes(16, "little"))
    require(stream(ghash) == GHASH and stream(polyval) == POLYVAL, "Review the RustCrypto vectors")
    return "".join(f"{a.hex()} {b.hex()}\n" for a, b in zip(ghash, polyval, strict=True)).encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with field_hash.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name == "iroha_p2p", "Expected the peer trial")
    print(f"Source tree {tree}", flush=True)
    expected = {"polyval::mul_x": 384}
    for module in ("ghash", "polyval"):
        expected.update({f"{module}::{op}": 384 for op in ("new", "update", "finalize")})
        expected[f"{module}::update_padded"] = 128
        expected[f"{module}::update_padded_range"] = 272
    run_comparisons("field_hash", args.driver, source / name, tree, vector_data(), expected, cases=(0, 22))


if __name__ == "__main__":
    main()
