"""Exercise the linked polynomial encodings, field transforms and ML-KEM-768 known answers."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import struct

if __package__:
    from .check import run_comparisons
else:
    from check import run_comparisons
from libraries.studies.qualification import require
from report import inventory


SIGNATURES = "1e3b35369b8488752341c30cfd4e3e4b86ce9cb6d7bd16dd13b852e29be83c25"
ANSWERS = "60d028fa910ad6e23462fc14d2b67811b9855421c4fd02a69a04e1d5256e0917"


def words(values):
    require(len(values) == 256, "Expected a 256-coefficient polynomial")
    return struct.pack("<256I", *values).hex()


def packing():
    # A single Python integer gives a reference independent of byte-buffer carry code.
    for width in range(1, 17):
        mask = (1 << width) - 1
        values = [(i * 11939 + i**3 + 3) & mask for i in range(256)]
        values[:4] = [0, 1, mask, mask // 2]
        values[-1] = mask
        packed = sum(x << (i * width) for i, x in enumerate(values))
        yield f"bits {width} {words(values)} {packed.to_bytes(32 * width, 'little').hex()}"


def evaluation(values, q, root, stride):
    """Evaluate at bit-reversed odd roots. ML-KEM splits even and odd coefficients."""
    n = 256 // stride
    bits = n.bit_length() - 1
    result = []
    for i in range(n):
        exponent = 2 * int(f"{i:0{bits}b}"[::-1], 2) + 1
        point = pow(root, exponent, q)
        for component in range(stride):
            y = 0
            for x in reversed(values[component::stride]):
                y = (y * point + x) % q
            result.append(y)
    return result


def transforms():
    for module, q, root, stride in [("mlkem768", 3329, 17, 2), ("mldsa65", 8380417, 1753, 1)]:
        for values in [[q - 1] + [0] * 254 + [1],
                       [(37 * i**3 + 13 * i + 17) % q for i in range(256)]]:
            transformed = evaluation(values, q, root, stride)
            yield f"ntt {module} {words(values)} {words(transformed)}"


def rounding():
    # The divisors for compression are odd. Decompression ties round upward.
    for width in [1, 4, 10]:
        scale = 1 << width
        for first in range(0, 3329, 256):
            raw = [(first + i) % 3329 for i in range(256)]
            encoded = [((2 * x * scale + 3329) // (2 * 3329)) % scale for x in raw]
            yield f"compress {width} {words(raw)} {words(encoded)}"
        for first in range(0, scale, 256):
            encoded = [(first + i) % scale for i in range(256)]
            decoded = [(2 * x * 3329 + scale) // (2 * scale) for x in encoded]
            yield f"decompress {width} {words(encoded)} {words(decoded)}"


def known_answers(source):
    raw = (source / "ml_kem/conformance/known_answers.json").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == ANSWERS, "Unexpected ML-KEM reference data")
    for row in json.loads(raw):
        op, given, expected = row["op"], row["input"], row["expected"]
        yield f"kem {op} {given} {expected}"
        if op == 3:
            # Each changed ciphertext must take the implicit rejection path.
            original = bytes.fromhex(given)
            for pos in [0, 543, 1087]:
                damaged = bytearray(original)
                damaged[64 + pos] ^= 1
                rejection = hashlib.shake_256(damaged[32:]).hexdigest(32)
                yield f"kem 3 {damaged.hex()} {rejection}"


def signatures(source):
    """Read the pinned 15 ACVP records and one PQClean record, then tamper with the final message."""
    data = (source / "ml_dsa/conformance/known-answers.bin").read_bytes()
    require(hashlib.sha256(data).hexdigest() == SIGNATURES, "Unexpected ML-DSA reference data")
    decisions = []
    while data:
        valid = data[0]
        context_length = int.from_bytes(data[5262:5264], "little")
        message_start = 5266 + context_length
        message_length = int.from_bytes(data[message_start - 2:message_start], "little")
        end = message_start + message_length
        require(end <= len(data) and valid in (0, 1), "Malformed ML-DSA frame")
        decisions.append(valid)
        key_and_signature = data[1:5262]
        context_and_message = data[5262:end]
        yield f"sig {valid} {key_and_signature.hex()} {context_and_message.hex()}"
        data = data[end:]
    require(len(decisions) == 16 and sum(decisions) == 4 and decisions[-1] == 1,
            "Incomplete ML-DSA records")
    yield f"range 1 {key_and_signature.hex()} {context_and_message.hex()}"
    damaged = context_and_message[:-1] + bytes([context_and_message[-1] ^ 1])
    yield f"range 0 {key_and_signature.hex()} {damaged.hex()}"


def vectors(source):
    rows = [*packing(), *transforms(), *rounding(), *known_answers(source), *signatures(source)]
    counts = Counter(row.split()[0] for row in rows)
    require(counts == {"bits": 16, "ntt": 4, "compress": 42, "decompress": 6, "kem": 15,
                       "sig": 16, "range": 2},
            "Incomplete lattice vectors")
    return ("\n".join(rows) + "\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with lattice.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name == "iroha_p2p", "Expected the peer trial")
    print(f"Source tree {tree}", flush=True)
    data = vectors(source)
    run_comparisons("lattice", args.driver, source / name, tree, data, {
        "mldsa65::transform": 4, "mldsa65::verify": 16, "mldsa65::verify_range": 2,
        "mlkem768::compress": 42, "mlkem768::decapsulate": 4, "mlkem768::decompress": 6,
        "mlkem768::encapsulate": 8, "mlkem768::public_key": 3, "mlkem768::transform": 4,
        "polynomial_encoding::decode": 80, "polynomial_encoding::decode12_mod_q": 3,
        "polynomial_encoding::encode": 95,
    }, cases=(7, 16))


if __name__ == "__main__":
    main()
