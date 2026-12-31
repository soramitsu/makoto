"""Compare published peer primitives with independent stream, polynomial and Argon2id vectors."""
import argparse
import hashlib
from pathlib import Path
import struct
import subprocess

if __package__:
    from .check import run_comparisons
else:
    from check import run_comparisons
from libraries.studies.qualification import require
from report import inventory


def chacha(key, tail, *, subkey=False):
    initial = struct.unpack("<16I", b"expand 32-byte k" + key + tail)
    state = list(initial)
    mask = 2**32 - 1
    for _ in range(10):
        for delta in (0, 1):
            for i in range(4):
                a, b, c, d = (4 * row + (i + row * delta) % 4 for row in range(4))
                for x, y, z, shift in [(a, b, d, 16), (c, d, b, 12), (a, b, d, 8), (c, d, b, 7)]:
                    state[x] = (state[x] + state[y]) & mask
                    bits = state[z] ^ state[x]
                    state[z] = ((bits << shift) | (bits >> (32 - shift))) & mask
    if subkey:
        return struct.pack("<8I", *state[:4], *state[12:])
    return struct.pack("<16I", *((a + b) & mask for a, b in zip(state, initial)))


def poly1305(key, message):
    r = int.from_bytes(key[:16], "little") & 0x0ffffffc0ffffffc0ffffffc0fffffff
    accumulator = 0
    for i in range(0, len(message), 16):
        block = int.from_bytes(message[i:i + 16] + b"\1", "little")
        accumulator = ((accumulator + block) * r) % (2**130 - 5)
    pad = int.from_bytes(key[16:], "little")
    return ((accumulator + pad) % 2**128).to_bytes(16, "little")


def streams():
    for i, length in enumerate([0, 1, 31, 63, 64, 65, 127, 128, 129, 257]):
        for counter in (0, 2**32 - 1, 2**32 - 2):
            seed = struct.pack("<II", i, counter)
            key = hashlib.sha256(seed).digest()
            nonce = hashlib.sha256(b"nonce" + seed).digest()[:12]
            tail = struct.pack("<I", counter) + nonce
            data = hashlib.shake_256(b"input" + seed).digest(length)
            valid = counter + (length + 63) // 64 <= 2**32
            if valid:
                stream = b"".join(chacha(key, struct.pack("<I", counter + j) + nonce)
                                  for j in range((length + 63) // 64))
                result = bytes(a ^ b for a, b in zip(data, stream))
            else:
                result = b""
            yield (f"chacha {key.hex()} {tail.hex()} {chacha(key, tail).hex()} "
                   f"{chacha(key, tail, subkey=True).hex()} {data.hex() or '-'} "
                   f"{int(valid)} {result.hex() or '-'}")

    for length in [0, 1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 257, 1024]:
        seed = struct.pack("<I", length)
        for key, data in [(b"\xff" * 32, b"\xff" * length),
                          (hashlib.sha256(seed).digest(), hashlib.shake_256(seed).digest(length))]:
            cuts = range(length + 1) if length == 33 else sorted({0, min(length, 15), length})
            for cut in cuts:
                yield (f"poly {key.hex()} {data.hex() or '-'} {cut} "
                       f"{poly1305(key, data[:cut]).hex()} {poly1305(key, data).hex()}")


# RustCrypto argon2 0.6.0, V0x13. The fourth word gives the split in KiB.
ARGON = {
    (8, 1, 1, 0): "e319521928b727fa6d4eb5e6d859079ef04de525dcaef564407a415547c2a306",
    (15, 2, 1, 3): "488a7c39f5e19192a0cc1889720d41e6760da1d33807b42d2da38d60d3462b24",
    (16, 2, 2, 9): "29df6316b4cc21c85060bb05d6b3886e42313614e79c5c3ddaaf88ad6a8ecd9d",
    (31, 2, 3, 13): "a5cd06154bac138712933848efe8459d763e71f121ffde5aff516028c24ea9cb",
    (32, 1, 4, 32): "78f4e3734aef1835b6b6efaec099786b71c743413db403972eea4addbb61e529",
}


def argon(reference):
    for (memory, passes, lanes, split), digest in ARGON.items():
        costs = struct.pack("<III", memory, passes, lanes)
        message = hashlib.sha256(b"observer solution" + costs).digest()
        salt = b"soranet.pow.solution.v1" + hashlib.sha256(b"challenge" + costs).digest()
        if reference:
            result = subprocess.check_output([reference.resolve()], input=costs + message + salt)
            require(bytes(map(int, result.split())).hex() == digest, "Changed Argon2id reference")
        yield f"argon {memory} {passes} {lanes} {split} {message.hex()} {salt.hex()} {digest}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with ciphers.mkt")
    parser.add_argument("--rust-reference", type=Path, help="argon2/conformance Rust reference executable")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name == "iroha_p2p", "Expected a peer trial")
    print(f"Source tree {tree}", flush=True)
    data = "\n".join([*streams(), *argon(args.rust_reference)]) + "\n"
    run_comparisons("ciphers", args.driver, source / name, tree, data.encode(), {
        "total": 1248, "peer scratch": 1,
    }, cases=(5, 14))


if __name__ == "__main__":
    main()
