"""Regenerate the BLS decisions of the pinned Rust implementation around the archived signatures."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import subprocess

FIXTURE_SHA256 = "168d6d7bdeb87d3b91c4887dbb5e62d8bbdffbe58a43f87307bfc5f4a1d4c6a8"


def archived(path):
    """Read the keys and signatures that blst 0.3.17 made. Its generator is no longer in this tree."""
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != FIXTURE_SHA256:
        raise ValueError("Review the archived BLS signatures")
    data = json.loads(raw)
    committee = [bytes.fromhex(data["keys"][i][0]) for i in data["committee"]]
    return committee, data["singles"], [row[:3] for row in data["groups"]]


def decisions(reference, wire, count):
    lines = subprocess.check_output([reference], input=wire).splitlines()
    if len(lines) != count or not set(lines) <= {b"0", b"1"}:
        raise ValueError(f"expected {count} decisions from the pinned reference")
    return [value == b"1" for value in lines]


def generate(conformance, reference, archive):
    original = runpy.run_path(str(conformance / "compare.py"))
    vectors = [*original["cases"](), *original["generated_cases"]([reference, "--generate"])]
    wire = b"".join(bytes([len(keys)]) + b"".join(keys) + msg + sig
                    for _, keys, msg, sig, _ in vectors)
    answers = decisions(reference, wire, len(vectors))
    for row, answer in zip(vectors, answers, strict=True):
        if answer != row[-1]:
            raise ValueError(f"blst disagrees with {row[0]}")

    committee, singles, signed = archived(archive)
    groups = [[seats, digests, sig, all(len(row) == len(set(row)) for row in seats)]
              for seats, digests, sig in signed]
    if (len(vectors), len(set(committee)), len(singles), len(groups)) != (83, 31, 9, 10):
        raise ValueError("unexpected fixture counts")

    keys = sorted({key for _, row, _, _, _ in vectors for key in row}
                  | {bytes(48), b"\xc0" + bytes(47), b"\x80" + bytes(47), b"\xff" * 48}
                  | set(committee))
    index = {key: i for i, key in enumerate(keys)}
    valid = decisions(reference, b"".join(b"\xff" + key for key in keys), len(keys))
    if not all(valid[index[k]] for k in committee):
        raise ValueError("generated roster contains an invalid public key")
    return {
        "keys": [[key.hex(), ok] for key, ok in zip(keys, valid, strict=True)],
        "aggregates": [[name, [index[k] for k in row], msg.hex(), sig.hex(), ok]
                       for name, row, msg, sig, ok in vectors],
        "committee": [index[k] for k in committee],
        "singles": singles,
        "groups": groups,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("conformance", "reference", "archive", "output"):
        parser.add_argument("--" + arg, type=Path, required=True)
    args = parser.parse_args()
    data = generate(args.conformance.resolve(), args.reference.resolve(), args.archive.resolve())
    raw = (json.dumps(data, separators=(",", ":"), sort_keys=True) + "\n").encode("ascii")
    args.output.write_bytes(raw)
    print(f"{args.output} sha256={hashlib.sha256(raw).hexdigest()}")
    print(", ".join(f"{len(rows)} {name}" for name, rows in data.items()))


if __name__ == "__main__":
    main()
