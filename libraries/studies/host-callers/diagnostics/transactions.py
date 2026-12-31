"""Check receipt and certificate hashes over lengths around compact and BLAKE2b boundaries."""
import argparse
from hashlib import blake2b
from pathlib import Path
import struct

if __package__:
    from .check import run_comparisons
else:
    from check import run_comparisons
from libraries.studies.qualification import require
from report import inventory
from writers.compare import crc64


def marked(data):
    h = bytearray(blake2b(data, digest_size=32).digest())
    h[-1] |= 1
    return h.hex()


def cases():
    # Fee digests include a four-byte external tag and compact payload length.
    for n in (0, 1, 122, 123, 124, 127, 128, 129, 249, 250, 251, 512):
        payload = bytes((131 * i + n + 7) % 256 for i in range(n))
        length = bytes([n]) if n < 128 else bytes([128 | (n & 127), n >> 7])
        field = length + payload
        digest = marked(bytes(4) + field)
        yield f"fee {n + 40} {digest} {field.hex()}\n"

    # Keep the version, root header and first three opaque fields. Regenerate
    # length and CRC over the body followed by the compact None certificate.
    for n in (0, 1, 84, 85, 86, 127, 128, 129, 212, 213, 214, 512):
        body = bytes((29 * i + n + 13) % 256 for i in range(n))
        header = b"\1NRT0\0\0" + bytes(range(16)) + b"\0"
        prefix = header + bytes([0xa5]) * 16 + b"\2" + body
        regenerated = body + b"\1\0"
        fields = struct.pack("<QQ", len(regenerated), crc64(regenerated))
        executed = header + fields + b"\2" + regenerated
        yield f"certificate {len(executed)} {marked(executed)} {prefix.hex()}\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with transactions.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name in ("iroha", "iroha_p2p"), "Expected a client or peer trial")
    print(f"Source tree {tree}", flush=True)
    run_comparisons("transactions", args.driver, source / name, tree, "".join(cases()).encode(), {
        "fee_receipt::source_matches": 84, "certified_outputs::same_executed_wire": 84,
    }, cases=(21, 51))


if __name__ == "__main__":
    main()
