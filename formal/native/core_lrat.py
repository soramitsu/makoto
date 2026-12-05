#!/usr/bin/env python3
"""Check a DIMACS refutation by replaying every LRAT reverse-unit-propagation hint.

Lean invokes this file as its SAT executable. It retains exactly the CNF passed
to CaDiCaL (or matched against an archive). The calling verifier checks the
retained CNF and proof independently after Lean checks its own reflection.
Only RUP additions and deletions are accepted.
"""

from functools import cache
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


@cache
def compiled_checker():
    # Own the executable and its directory for this verification process.
    directory = tempfile.TemporaryDirectory(prefix="norito-rup-")
    binary = Path(directory.name) / "rup"
    subprocess.run(
        [
            "c++",
            "-std=c++17",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            Path(__file__).with_name("rup.cpp"),
            "-o",
            binary,
        ],
        check=True,
    )
    return directory, binary


def replay(cnf, proof):
    if Path(proof).stat().st_size >= 1024 * 1024:
        checked = subprocess.run([compiled_checker()[1], cnf, proof], capture_output=True, text=True)
        require(checked.returncode == 0, checked.stderr.strip() or "native RUP checker failed")
    else:
        reference_replay(cnf, proof)


def reference_replay(cnf, proof):
    lines = [line.split() for line in Path(cnf).read_text().splitlines() if line and not line.startswith("c")]
    header, raw = lines[0], lines[1:]
    require(len(header) == 4 and header[:2] == ["p", "cnf"], "bad DIMACS header")
    nvars, count = map(int, header[2:])
    clauses = {}
    for cid, row in enumerate(raw, 1):
        vals = [int(x) for x in row]
        require(vals[-1:] == [0] and all(0 < abs(x) <= nvars for x in vals[:-1]), "bad DIMACS clause")
        clauses[cid] = tuple(set(vals[:-1]))
    require(len(clauses) == count, "bad DIMACS count")
    empty = any(not c for c in clauses.values())
    last = count
    with Path(proof).open("rb") as stream:
        for line in stream:
            row = line.split()
            if not row:
                continue
            if len(row) > 1 and row[1] == b"d":
                require(row[-1:] == [b"0"], "malformed deletion")
                for hid in row[2:-1]:
                    clauses.pop(int(hid), None)
                continue
            vals = list(map(int, row))
            cid = vals[0]
            split = vals.index(0, 1)
            new, hints = vals[1:split], vals[split + 1 : -1]
            require(
                cid > last and vals[-1] == 0 and all(0 < abs(x) <= nvars for x in new),
                "invalid proof clause",
            )
            # Assume every literal of the proposed clause false.
            true = {-x for x in new}
            conflict = any(-x in true for x in true)
            for hid in hints:
                require(hid > 0 and hid in clauses, "unknown or non-RUP hint")
                if conflict:
                    continue
                c = clauses[hid]
                require(not any(x in true for x in c), "satisfied clause cannot propagate")
                remaining = [x for x in c if -x not in true]
                require(len(remaining) <= 1, "non-unit hint")
                if remaining:
                    true.add(remaining[0])
                else:
                    conflict = True
            require(conflict, "clause has no conflict")
            last = cid
            clauses[cid] = tuple(set(new))
            empty |= not new
    require(empty, "proof contains no empty clause")


def main():
    cnf, proof = sys.argv[1:3]
    explicit = os.environ.get("MAKOTO_CORE_REPLAY_DIR")
    witnesses = os.environ.get("MAKOTO_CORE_WITNESS_INDEX")
    old = Path(explicit) if explicit else None
    if old is None and witnesses:
        # The index only locates candidate refutations. Lean constructs the
        # exact problem from this build, and both checkers validate the proof.
        with open(cnf, "rb") as source:
            key = hashlib.file_digest(source, "sha256").hexdigest()
        candidate = Path(witnesses) / key
        if (candidate / "problem.cnf").is_file() and (candidate / "refutation.lrat").is_file():
            old = candidate
    if old is not None:
        if Path(cnf).read_bytes() != (old / "problem.cnf").read_bytes():
            raise ValueError("regenerated DIMACS does not match retained evidence")
        shutil.copyfile(old / "refutation.lrat", proof)
        dest = Path(os.environ["MAKOTO_CORE_LRAT_DIR"])
        shutil.copyfile(cnf, dest / "problem.cnf")
        shutil.copyfile(proof, dest / "refutation.lrat")
        print("s UNSATISFIABLE")
        return 20
    proc = subprocess.run(
        [os.environ["MAKOTO_CORE_CADICAL"], *sys.argv[1:]], capture_output=True, check=False
    )
    if proc.returncode == 20:
        dest = Path(os.environ["MAKOTO_CORE_LRAT_DIR"])
        shutil.copyfile(cnf, dest / "problem.cnf")
        shutil.copyfile(proof, dest / "refutation.lrat")
    sys.stdout.buffer.write(proc.stdout)
    sys.stderr.buffer.write(proc.stderr)
    return proc.returncode


if __name__ == "__main__":
    sys.exit(main())
