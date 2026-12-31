"""Compare peer record lengths, X25519 output handling and ChaCha20-Poly1305 bytes."""
import argparse
from hashlib import shake_256
from pathlib import Path
from struct import pack

if __package__:
    from .check import run_comparisons
    from .ciphers import chacha, poly1305
else:
    from check import run_comparisons
    from ciphers import chacha, poly1305
from libraries.studies.qualification import require
from report import inventory


def seal(key, nonce, aad, message):
    """RFC 8439 construction, with the HChaCha subkey for extended nonces."""
    if len(nonce) == 24:
        key = chacha(key, nonce[:16], subkey=True)
        nonce = bytes(4) + nonce[16:]

    def block(i):
        return chacha(key, pack("<I", i) + nonce)

    def padded(data):
        return data + bytes(-len(data) % 16)

    stream = b"".join(block(1 + i // 64) for i in range(0, len(message), 64))
    ciphertext = bytes(x ^ y for x, y in zip(stream, message))
    mac = padded(aad) + padded(ciphertext) + pack("<QQ", len(aad), len(message))
    return ciphertext + poly1305(block(0)[:32], mac)


def vector_data():
    lines = []
    lengths = (0, 1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 129)
    for width in (12, 24):
        for i, n in enumerate(lengths):
            def data(label, size):
                return shake_256(label + bytes([width, n])).digest(size)

            key, nonce = data(b"key", 32), data(b"nonce", width)
            aad = data(b"aad", lengths[-1 - i])
            message = data(b"msg", n)
            fields = key, nonce, aad, message, seal(key, nonce, aad, message)
            lines.append(" ".join(field.hex() or "-" for field in fields) + "\n")
    return "".join(lines).encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with peer_bytes.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name == "iroha_p2p", "Expected the peer trial")
    print(f"Source tree {tree}", flush=True)
    expected = {"credit_session::offer_prefix": 15, "x25519_dalek::store_shared": 257}
    for prefix in ("", "x"):
        expected[f"chacha20poly1305::{prefix}seal"] = 24
        expected[f"chacha20poly1305::{prefix}open"] = 36
    run_comparisons("peer_bytes", args.driver, source / name, tree, vector_data(), expected, cases=(6, 30))


if __name__ == "__main__":
    main()
