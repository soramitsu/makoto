"""Check known answers, boundary lengths and incomplete records on ten built drivers."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import tempfile
import tomllib

PROGRAMS = (
    "blst/conformance",
    "blst/conformance/groups",
    "chacha20poly1305/conformance",
    "iroha_pasta/conformance/group",
    "ivm_abi/conformance",
    "ivm_artifact_admission/conformance",
    "kaigi_zk/conformance",
    "ml_dsa/conformance",
    "ml_kem/conformance",
    "sm2/conformance",
)


def controls(libraries, program):
    directory = libraries / program
    name = tomllib.loads((directory / "Kamotsu.toml").read_text())["package"]["name"]
    executable = (directory / "target/debug" / name).resolve(strict=True)
    exits = []

    def run(data=b"", status=0, expected=None, args=()):
        result = subprocess.run([executable, *args], input=data, capture_output=True,
                                timeout=180, env={"PATH": ""})
        if result.returncode != status or (expected is not None and result.stdout != expected):
            raise AssertionError(f"{program} case {len(exits) + 1}, {len(data)} bytes, expected "
                                 f"exit {status}, got {result.returncode}, output {result.stdout[:100]!r}, "
                                 f"stderr {result.stderr[:240]!r}")
        exits.append(status)

    if program == "ml_dsa/conformance":
        official = (directory / "known-answers.bin").read_bytes()
        run(official)
        run(official[:-1], 2)
        for op in (0, 1, 2):
            run(bytes([op]), 2)
        # Expected negative. A truncated record must never pass as an invalid signature.
        neg = bytes(1 + 1952 + 3309)
        run(neg + bytes(4))
        run(neg + b"\1\1", 2)
        run(neg + b"\0\0\1\0", 2)
        run(neg + b"\0\0\xff\xff" + bytes(65535))
        run(neg + b"\0\0\xff\xff" + bytes(65534), 2)
        run(neg + b"\0\1" + bytes(256) + bytes(2))
        run(b"\1" + neg[1:] + bytes(4), 1)
    elif program == "ml_kem/conformance":
        rows = json.loads((directory / "known_answers.json").read_bytes())
        frames = [bytes([r["op"]]) + bytes.fromhex(r["input"]) + bytes.fromhex(r["expected"]) for r in rows]
        if len(frames) != 12:
            raise ValueError("Expected all 12 known answers")
        run(b"".join(frames))
        for frame in frames:
            run(frame[:-1], 1)
        for op in (1, 2, 3):
            run(bytes([op]), 1)
    elif program == "blst/conformance":
        cases = []
        for spec in sorted((directory / "vectors").glob("*/*.json")):
            obj = json.loads(spec.read_bytes())
            row = obj["input"]
            keys = row["pubkeys"] if "pubkeys" in row else [row["pubkey"]]
            fields = [*keys, row["message"], row["signature"]]
            wire = bytes([len(keys)]) + b"".join(bytes.fromhex(x.removeprefix("0x")) for x in fields)
            cases.append((wire, obj["output"]))
        if len(cases) != 41 or {v for _, v in cases} != {True, False}:
            raise ValueError("Expected all 41 BLS vectors, including both verdicts")
        run(b"".join(s for s, _ in cases), 0, b"".join(b"1\n" if v else b"0\n" for _, v in cases))
        run(bytes([32]), 1)
        run(bytes([255]) + bytes(47), 1)
        run(bytes([31]) + bytes(1488 + 128), 0, b"0\n")
        run(bytes([31]) + bytes(1488 + 127), 1)
    elif program == "blst/conformance/groups":
        run(bytes([1, 31]) + bytes(1488 + 32 + 96), 0, b"0\n")
        run(bytes([32]), 1)
        run(bytes([1]), 2)
        run(bytes([1, 32]), 3)
        run(bytes([2, 16, 16]), 3)
        run(bytes([1, 255]), 3)
    elif program == "ivm_abi/conformance":
        record = bytes([5, 0]) + struct.pack("<QQQ", 1, 2, 3) + bytes([0])
        run(record)
        for n in range(1, len(record)):
            run(record[:n], 1)
        run(record[:-1] + b"\1", 1)
        run(bytes([1, 0]) + bytes(8) + bytes([1]))
        run(bytes([2, 0]) + bytes(13) + bytes([50]), 1)
        run(bytes([3, 0]) + bytes(5))
        run(bytes([7, 0]) + bytes(20), 1)
        run(bytes([6, 0]) + bytes(4))
    elif program == "ivm_artifact_admission/conformance":
        # RAW and RAW_CODE in ivm_artifact_admission/src/literal_admission.spec.mkt.
        raw = bytes.fromhex("49564d00010100000000000000000001bdd5188fba28f664a4c672746934450e"
                            "f1aa4a2e53fe3f3a5433ea0ff73dd84900000000")
        checked = b"\1\1" + struct.pack("<II", len(raw), 48) + raw + struct.pack("<IIII", 0, 48, 48, 48)
        run(checked + b"\0")
        run(checked[:-4] + struct.pack("<I", 49) + b"\0", 1)
        for n in range(len(checked) + 1):
            run(checked[:n], 2)
        rejected = bytes([2, 0]) + bytes(8) + b"\0"
        run(rejected)
        for n in range(len(rejected)):
            run(rejected[:n], 2)
        run(bytes([4]), 2)
        run(bytes([2, 0]) + struct.pack("<II", 1048626, 0), 2)
        run(bytes([1, 0]) + bytes(8) + bytes(15), 2)
    elif program == "chacha20poly1305/conformance":
        with tempfile.TemporaryDirectory() as tmp:
            inp, out = Path(tmp) / "input", Path(tmp) / "output"

            def file_case(frame, status, want):
                inp.write_bytes(frame)
                out.unlink(missing_ok=True)
                run(status=status, args=(inp, out))
                if out.read_bytes() != want:
                    raise AssertionError(f"Unexpected output file in case {len(exits)}")

            def frame(op, msg):
                return bytes([op]) + b"Q" * 32 + b"\7" * 12 + struct.pack("<HI", 6, len(msg)) + b"header" + msg

            wire = bytes.fromhex("bede36f9defb8b3a12380802e7f01dcb2059904c583b95")
            plain = frame(0, b"payload")
            file_case(plain, 0, wire)
            file_case(frame(3, wire), 0, b"payload")
            file_case(frame(3, wire[:-1] + b"\x94"), 3, b"")
            file_case(plain[:-1], 1, b"")
            file_case(plain + b"\0", 1, b"")
            file_case(plain[:50], 1, b"")
            file_case(bytes(45) + struct.pack("<HI", 4097, 0), 1, b"")
            file_case(bytes(45) + struct.pack("<HI", 0, 524305), 1, b"")
            run(status=1, args=(inp,))
            run(status=1)
    elif program == "sm2/conformance":
        record = bytes(40)
        run(record)
        for n in range(1, len(record)):
            run(record[:n], 2)
        run(b"\x20\x45", 2)
    elif program == "kaigi_zk/conformance":
        for seg in (0, 1, 0x12345678, 0xffffffff):
            for ms in (1, 2**64 - 1):
                fields = struct.pack("<IQQ", seg, ms, 2**64 - 1)
                packet = b"\1" + bytes(176) + fields + bytes(96)
                words = b"".join(v.to_bytes(32, "little") for v in (seg, ms, 2**64 - 1))
                expected = bytes(512) + words + bytes(64)
                run(packet, 0, b"".join(str(b).encode() + b"," for b in expected) + b"\n")
        run(b"\2", 2)
        run(bytes(292), 2)
        run(b"\0" + bytes(168) + b"\xff" * 8 + bytes(116), 0, b"\n")
    elif program == "iroha_pasta/conformance/group":
        for curve in (0, 1):
            run(bytes([curve, 11]) + bytes(4), 0, b"0," * 32 + b"\n")
            run(bytes([curve, 10]) + bytes(3), 1)
            run(bytes([curve, 0, 1, 4, 0, 0]), 1)
    if not exits:
        raise ValueError(f"No tests for {program}")
    print(f"{program} passed {len(exits)} cases", flush=True)
    return exits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("libraries", nargs="?", type=Path, help="repaired export with checked debug builds")
    parser.add_argument("--list", action="store_true", help="list the required builds")
    args = parser.parse_args()
    if args.list:
        print(*PROGRAMS, sep="\n")
        return
    if args.libraries is None:
        parser.error("Supply the library directory or --list")
    exits = [status for program in PROGRAMS for status in controls(args.libraries, program)]
    print(f"{len(exits)} process runs, {sum(s != 0 for s in exits)} expected nonzero exits")


if __name__ == "__main__":
    main()
