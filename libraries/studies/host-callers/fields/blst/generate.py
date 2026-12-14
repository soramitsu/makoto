"""Regenerate deterministic BLS test inputs and decisions from the pinned Rust implementation."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import subprocess


def decisions(reference, wire, count):
    lines = subprocess.check_output([reference], input=wire).splitlines()
    if len(lines) != count or not set(lines) <= {b"0", b"1"}:
        raise ValueError(f"expected {count} decisions from the pinned reference")
    return [value == b"1" for value in lines]


def generate(conformance, reference, extra):
    original = runpy.run_path(str(conformance / "compare.py"))
    vectors = [*original["cases"](), *original["generated_cases"]([reference, "--generate"])]
    wire = b"".join(bytes([len(keys)]) + b"".join(keys) + msg + sig
                    for _, keys, msg, sig, _ in vectors)
    answers = decisions(reference, wire, len(vectors))
    for row, answer in zip(vectors, answers, strict=True):
        if answer != row[-1]:
            raise ValueError(f"blst disagrees with {row[0]}")

    committee, singles, groups = [], [], []
    for line in subprocess.check_output([extra], text=True).splitlines():
        kind, data = line.split(" ", 1)
        if kind == "key":
            committee.append(bytes.fromhex(data))
        elif kind == "single":
            msg, dst, aug, sig = data.split(" ")
            singles.append([msg, dst, aug, sig])
        elif kind == "group":
            seats, digests, sig = data.rsplit(" ", 2)
            seats = json.loads(seats)
            unique = all(len(row) == len(set(row)) for row in seats)
            groups.append([seats, digests, sig, unique])
        else:
            raise ValueError(f"unexpected vector type {kind}")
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
    for arg in ("conformance", "reference", "extra", "output"):
        parser.add_argument("--" + arg, type=Path, required=True)
    args = parser.parse_args()
    data = generate(args.conformance.resolve(), args.reference.resolve(), args.extra.resolve())
    raw = (json.dumps(data, separators=(",", ":"), sort_keys=True) + "\n").encode("ascii")
    args.output.write_bytes(raw)
    print(f"{args.output} sha256={hashlib.sha256(raw).hexdigest()}")
    print(", ".join(f"{len(rows)} {name}" for name, rows in data.items()))


if __name__ == "__main__":
    main()
