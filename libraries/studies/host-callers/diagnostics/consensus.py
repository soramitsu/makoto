"""Check committee bitmaps, rosters, QC and timeout shapes, and compact certificates in a host trial."""
import argparse
import hashlib
import re
import struct
from pathlib import Path
import subprocess
import tempfile

if __package__:
    from .check import compile_driver
else:
    from check import compile_driver
from libraries.studies.qualification import isolated_env, require
from report import inventory
from writers.compare import crc64


def compact_frame(name, payload):
    schema = hashlib.sha256(b"norito:v1:type-name\0" + name).digest()[:16]
    header = b"NRT0\0\0" + schema + struct.pack("<BQQB", 0, len(payload), crc64(payload), 2)
    return header + payload


def vote_cases():
    """Compare little-endian wire fields with independently hashed big-endian vote messages."""
    name = b"iroha_sumeragi::Qc"
    words = [0, 1, 2**32 - 1, 2**32, 0xfedcba9876543210, 2**64 - 1]

    def field(data):
        assert len(data) < 128
        return bytes([len(data)]) + data

    def word(n):
        return field(struct.pack("<Q", n))

    rows = []
    for i, epoch in enumerate(words):
        height, view = words[i - 1], words[i - 2]
        instance, context, block, result = [
            hashlib.sha256(bytes([i, j])).digest() for j in range(4)
        ]
        for tag in [0, 1]:
            message = (b"sumeragi/sig" + bytes([2 + tag]) + instance + struct.pack(">Q", epoch)
                       + context + struct.pack(">QQ", height, view) + block + result)
            assert len(message) == 165
            expected = hashlib.sha256(message).hexdigest()
            fields = (field(struct.pack("<I", tag)) + field(field(instance))
                      + field(word(epoch) + field(field(context))) + word(height) + word(view)
                      + field(field(block)) + field(field(result)))
            # Signer selection and signature bytes are outside the vote preimage.
            for n in [1, 4]:
                bitmap = struct.pack("<Q", n) + bytes([7]) * n
                payload = fields + field(field(bitmap)) + field(field(bytes([n]) * 96))
                frame = compact_frame(name, payload)
                rows.append(f"{expected} {frame.hex()}\n")
                if i == tag == 0 and n == 1:
                    for at in [0, 6, 23, 31, 39, 40, len(frame) - 1]:
                        changed = bytearray(frame)
                        changed[at] ^= 1
                        rows.append(f"- {changed.hex()}\n")
                    for bad in (payload[:-1], payload + b"\0", b"\x04\x02" + payload[2:]):
                        rows.append(f"- {compact_frame(name, bad).hex()}\n")
    return "".join(rows).encode()


def boundary_cases():
    """Generate authenticated transcripts separately from the Makoto frame and hash code."""
    name = b"iroha_data_model::sumeragi_finality::ExecutionResultCommitment"
    height = 0xfedcba9876543210
    maximum = 2**64 - 1

    def frame(payload):
        return compact_frame(name, payload)

    def prefix(height, flags):
        result = bytearray(b"SCCP/FINALITY/V1" + bytes(range(32)) + struct.pack(">QQB", height, maximum, flags))
        result.extend(bytes(221 - len(result)))
        if flags:
            result[65:69] = struct.pack(">I", 512)
            result[69] = 1
            result[101:109] = struct.pack(">Q", 2**32)
            result[109] = 1
            result[141:149] = struct.pack(">Q", maximum - 1)
            result[149] = 1
        if flags == 3:
            result[181:189] = struct.pack(">Q", 2592000000)
            result[189] = 1
        return bytes(result)

    def digest(x, body):
        h = bytearray(hashlib.blake2b(b"iroha/sumeragi/result-body/v1" + body, digest_size=32).digest())
        h[-1] |= 1
        return hashlib.sha256(b"iroha/sumeragi/result/v1" + x + h).digest()

    def changed(data, i):
        return data[:i] + bytes([data[i] ^ 1]) + data[i + 1:]

    rows = []

    def add(x, body, accepted, *, h=height, expected=None):
        checksum = expected if expected is not None else digest(x, body)
        rows.append(f"{int(accepted)} {h} {checksum.hex()} {(x + body).hex()}\n")

    # Span offsets and the untouched trailing bytes are supplied by the driver.
    for flags, length in [(0, 0), (1, 57), (3, 58), (3, 59), (0, 256)]:
        add(prefix(height, flags), frame(bytes(range(length))), True)
    x = prefix(height, 0)
    body = frame(b"body")
    add(prefix(maximum, 0), body, True, h=maximum)
    add(prefix(0, 0), body, False, h=0)
    add(x, body, False, h=height - 1)
    add(x, body, False, expected=changed(digest(x, body), 31))
    add(x, changed(body, 40), False, expected=digest(x, body))
    # Recompute the outer result hash to exercise the independent inner checks.
    for i in [0, 6, 23, 31, 39, 40]:
        add(x, changed(body, i), False)
    for i in [0, 64, 220]:
        add(changed(x, i), body, False)
    for i in [68, 108, 148, 188, 189]:
        add(changed(prefix(height, 3), i), body, False)
    add(prefix(maximum, 3), body, False, h=maximum)
    return "".join(rows).encode()


def check_transcript(output):
    """Require the full committee suite even when using a prebuilt driver."""
    expected = [
        r"10 tests, 58 examples and [1-9][0-9]* checks held",
        r"sumeragi::exact_signers_prefix matched 2275 cases \(99 accepted, [1-9][0-9]* checks held\)",
        r"sumeragi::global_authority_prefix matched 261 cases \(10 accepted, [1-9][0-9]* checks held\)",
        r"sumeragi::qc_shape matched 615 cases \(21 accepted, [1-9][0-9]* checks held\)",
        r"sumeragi::timeout_shape matched 1131 cases \(100 accepted, [1-9][0-9]* checks held\)",
        r"qc_wire::decode matched 354 cases \(8 accepted, [1-9][0-9]* checks held\)",
        r"epoch_boundary::authenticated_body matched 55 cases \(6 accepted, [1-9][0-9]* checks held\)",
        r"Matched 24 vote digests and rejected 10 malformed frames \([1-9][0-9]* checks held\)",
    ]
    lines = output.splitlines()
    if len(lines) != len(expected):
        raise ValueError(f"Expected {len(expected)} consensus results, got {len(lines)}")
    for pattern, line in zip(expected, lines):
        if not re.fullmatch(pattern, line):
            raise ValueError(f"Unexpected consensus result {line!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--driver", type=Path, help="previously built consensus.rs")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name in ("iroha", "iroha_p2p"), "Expected a client or peer trial")
    print(f"Source tree {tree}", flush=True)
    with tempfile.TemporaryDirectory(prefix="consensus-") as tmp:
        work = Path(tmp).resolve()
        driver = args.driver.resolve() if args.driver else compile_driver(work, "consensus")
        output = subprocess.check_output([driver, source / name, tree], cwd=work,
                                         input=boundary_cases() + vote_cases(), env=isolated_env(work)).decode()
        check_transcript(output)
        print(output, end="")


if __name__ == "__main__":
    main()
