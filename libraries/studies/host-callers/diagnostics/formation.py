"""Compare the peer's genesis roster, SHA-256 pins, epoch frames and original fee spans."""
import argparse
from hashlib import blake2b, sha256, shake_256
from pathlib import Path
import struct

if __package__:
    from .check import run_comparisons
    from .consensus import compact_frame
else:
    from check import run_comparisons
    from consensus import compact_frame
from libraries.studies.qualification import require
from report import inventory


def field(raw):
    n = len(raw)
    prefix = bytearray()
    while n >= 128:
        prefix.append(128 + (n & 127))
        n >>= 7
    return bytes(prefix) + bytes([n]) + raw


def scalar(value, n):
    return field(value.to_bytes(n, "little"))


def marked(data):
    digest = blake2b(data, digest_size=32).digest()
    return digest[:-1] + bytes([digest[-1] | 1])


def epoch_cases():
    network = bytes(range(32))
    layout = b"".join(scalar(v, n) for v, n in
                      [(0, 4), (262144, 4), (4, 2), (2, 2), (16777216, 8), (1024, 4)])
    for count, mode in [(4, 0), (7, 1), (31, 1)]:
        # The policy context accepts an already authenticated roster. These are opaque bytes.
        keys = sorted(shake_256(bytes([i])).digest(48) for i in range(count))
        proofs = [shake_256(k).digest(96) for k in keys]
        generation = sha256(b"iroha:validator-generation:v1\0\1\0" + network
                            + struct.pack("<QI", 0, count) + b"".join(keys)).digest()
        last = 0xfedcba9876543210 if mode else 2**64-1
        seed = bytes(range(32)) if mode else marked(b"iroha:native-permissioned-leader:v1\0" + network)
        auth = (scalar(1, 2) + field(network) + b"".join(scalar(n, 8) for n in [0, 1, last, 0])
                + field(generation) + scalar(0, 4) + field(bytes(32))*2 + scalar(0, 4))
        members = bytearray(struct.pack("<Q", count))
        for k, proof in zip(keys, proofs):
            peer = field(struct.pack("<Q", 49) + b"".join(scalar(v, 1) for v in b"\x02"+k))
            members.extend(field(field(peer) + field(struct.pack("<Q", 96) + proof)))
        body = (field(layout) + scalar(1, 2) + field(network) + scalar(mode, 4)
                + field(auth) + field(members) + field(seed))
        frame = compact_frame(b"iroha_data_model::sumeragi::epoch::ValidatorEpochContextV1", body)
        digest = marked(b"iroha:native-validator-epoch:v1\0" + frame)
        yield (f"epoch {count} {mode} {last} {b''.join(keys).hex()} {b''.join(proofs).hex()} "
               f"{generation.hex()} {frame.hex()} {digest.hex()}")


def pins():
    data = shake_256(b"operator pin").digest(513)
    for n in [0, 1, 55, 56, 63, 64, 65, 255, 256, 257, 511, 512, 513]:
        yield f"pin {data.hex()} {n} {sha256(data[:n]).hexdigest()}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with formation.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name == "iroha_p2p", "Expected the peer trial")
    print(f"Source tree {tree}", flush=True)
    lines = [*pins(), *epoch_cases()]
    expected = {
        "genesis_roster::insertion_point": 74, "genesis_roster::insert": 2,
        "genesis_roster::pinned": 26, "genesis_fees::take": 605,
        "genesis_fees::string": 128, "genesis_fees::exemptions": 8,
        "genesis_epoch::generation": 3, "genesis_epoch::encode_global": 8,
        "genesis_epoch::global": 3, "genesis_epoch::framed_digest": 2,
    }
    run_comparisons("formation", args.driver, source / name, tree, ("\n".join(lines)+"\n").encode(), expected,
                    cases=(4, 18))


if __name__ == "__main__":
    main()
