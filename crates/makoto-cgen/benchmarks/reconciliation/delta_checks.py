#!/usr/bin/env python3
"""Check deferred publication using the original Rust loop and exact Python totals.

Use --out for a new run, --replay for a data-only comparison of every call.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import mixes

require, digest = mixes.require, mixes.digest
MAX = 2**64 - 1
LIMIT = MAX - 131_072
WIDE = 2**128 - 1
HEADER = "case,step,accepted,code,maintenance,scheduled,collected,waived,payments,qualifying,fees"


def opening(field, high):
    """The seven opening values are independent. Conservation applies only to changes."""
    def amount(k):
        return ((high if field in (k, 0) else k) << 64) + MAX - k
    return 17, amount(1), amount(2), amount(3), 37, amount(5), amount(6)


def sums(pattern, n):
    """Closed forms over the periodic receipts, independent of the checked Rust loop."""
    if pattern == 0:
        # Full collection, payment, full waiver, partial collection.
        cycles, rest = divmod(n, 4)
        payments = cycles + (rest >= 2)
        collected = (cycles + (rest >= 1)) * MAX + cycles * (MAX // 2)
    elif pattern == 1:
        payments, collected = 0, 0
    else:
        payments, collected = n, 0
    maintenance = n - payments
    return (maintenance, MAX * maintenance, collected, MAX * maintenance - collected,
            payments, MAX * payments, MAX * payments)


def cases():
    # Place each of the three high words, then all three, at every boundary.
    for field in (1, 2, 3, 0):
        for high in (LIMIT - 1, LIMIT, LIMIT + 1):
            seed = opening(field, high)
            for pattern in range(3):
                for n in (0, 1, 2, 3, 4, 17, 65_535):
                    yield seed, pattern, n, 0
            for n in (0, 1, 5, 65_532):
                for code in (1, 2, 3, 6):
                    yield seed, 0, n, code
    # The next row is a maximal maintenance charge. Fill one field exactly
    # so that the first refusal, even on a one-row retry, is predetermined.
    for n in (0, 5, 65_532):
        for field, code, limit in ((0, 4, MAX), (1, 5, WIDE), (2, 5, WIDE)):
            seed = list(opening(0, LIMIT))
            seed[field] = limit - sums(0, n)[field]
            yield tuple(seed), 0, n, code


def expected():
    """Reproduce all public observations with unbounded integers."""
    for i, (seed, pattern, n, code) in enumerate(cases()):
        def after(end):
            return tuple(a + b for a, b in zip(seed, sums(pattern, end)))

        cut = min(n, 2)
        head, final = after(cut), after(n)
        yield i, "head", cut, 0, *head
        yield i, "whole", n, code, *final
        yield i, "empty", 0, 0, *head
        yield i, "tail", n - cut, code, *final
        if code:
            yield i, "retry", 0, code, *final
            if code not in (4, 5):
                # Skip precisely the refused row. Resume on the two untouched rows.
                tail = tuple(x + b - a for x, a, b in zip(
                    final, sums(pattern, n + 1), sums(pattern, n + 3)))
                yield i, "resume", 2, 0, *tail
                yield i, "resume_split", 2, 0, *tail
    for j in range(9):
        yield i + 1 + j, "shape", 0, 7, *next(cases())[0]


def inputs(base):
    table = "".join(f"    ({seed}, {pattern}, {n}, {code}),\n"
                    for seed, pattern, n, code in cases())
    return {
        "main.rs": Path(__file__).with_suffix(".rs.in").read_bytes(),
        "cases.rs": ("&[\n" + table + "]\n").encode("ascii"),
        **{name: (base / name).read_bytes() for name in
           ("selfcheck.rs", "oracles.rs", "timing.rs", "kernel.o")},
    }


def manifest(base, fixture, out):
    require(fixture.reference == mixes.SOURCES["selfcheck.rs"], "need original Rust loop")
    body = mixes.check_inputs(base, fixture)
    sources = inputs(base)
    files = {}
    for name in (*sources, "measure", "snapshots.csv"):
        p = out / name
        require(p.is_file() and not p.is_symlink(), "missing or indirect " + name)
        if name in sources:
            require(p.read_bytes() == sources[name], "changed input " + name)
        files[name] = digest(p)
    require(mixes.arm.linked(out / "measure") == body, "changed linked batch")
    return {
        "format": 1, "primary": digest(base / "manifest.json"), "linked_sha256": fixture.body,
        "command": mixes.compile_commands(True)[1], "files": files,
        "rustc": json.loads((base / "manifest.json").read_bytes())["versions"]["rustc"],
    }


def replay(base, fixture, out):
    """Inspect the code and snapshots without executing any stored program."""
    index = manifest(base, fixture, out)
    path = out / "manifest.json"
    require({p.name for p in out.iterdir()} == set(index["files"]) | {path.name},
            "unexpected delta check files")
    require(path.is_file() and not path.is_symlink()
            and path.read_bytes() == (json.dumps(index, indent=2) + "\n").encode(),
            "changed delta check manifest")
    steps, codes = Counter(), Counter()
    accepted = 0
    with (out / "snapshots.csv").open("rb") as f:
        require(f.readline() == (HEADER + "\n").encode(), "wrong snapshot header")
        for row in expected():
            case, step, n, code = row[:4]
            require(f.readline() == (",".join(map(str, row)) + "\n").encode("ascii"),
                    f"wrong delta snapshot {case}/{step}")
            steps[step] += 1
            codes[code] += 1
            accepted += n
        require(not f.read(1), "extra delta snapshot")
    return {
        "limit": LIMIT, "ledgers": steps["whole"], "snapshots": sum(steps.values()),
        "accepted_across_calls": accepted, "steps": dict(steps),
        "by_code": [codes[k] for k in range(8)], "manifest_sha256": digest(path),
        "snapshots_sha256": index["files"]["snapshots.csv"],
    }


def run(base, fixture, out):
    """Link the frozen object to a fresh driver. Retain a replayable transcript."""
    require(fixture.reference == mixes.SOURCES["selfcheck.rs"], "need original Rust loop")
    body = mixes.check_inputs(base, fixture)
    rust = mixes.compile_commands(True)[1]
    version = subprocess.check_output([rust[0], "--version"], text=True).strip()
    require(version == json.loads((base / "manifest.json").read_bytes())["versions"]["rustc"],
            "different Rust compiler")
    out.mkdir(exist_ok=True)
    require(not any(out.iterdir()), "output must be empty")
    for name, data in inputs(base).items():
        (out / name).write_bytes(data)
    subprocess.run(rust, check=True, cwd=out)
    require(mixes.arm.linked(out / "measure") == body, "different linked batch")
    binary = digest(out / "measure")
    with (out / "snapshots.csv").open("xb") as log:
        subprocess.run(["./measure"], cwd=out, check=True, stdout=log)
    require(digest(out / "measure") == binary, "executable changed during checks")
    mixes.write(out / "manifest.json", manifest(base, fixture, out))
    return replay(base, fixture, out)


def controls(base, fixture, out):
    """Alter only temporary copies and refresh each local file hash before replay."""
    replay(base, fixture, out)
    batch = mixes.arm.linked(base / "measure")
    changes = [
        ("opening", "snapshots.csv", lambda b: b.replace(b"0,whole,0,0,17,", b"0,whole,0,0,18,", 1),
         "wrong delta snapshot 0/whole"),
        ("retry", "snapshots.csv", lambda b: b.replace(b"retry,0,1,", b"retry,0,0,", 1),
         "wrong delta snapshot"),
        ("missing", "snapshots.csv", lambda b: b[:b.rindex(b"\n", 0, -1) + 1], "wrong delta snapshot"),
        ("extra", "snapshots.csv", lambda b: b + b"\n", "extra delta snapshot"),
        ("linked batch", "measure", lambda b: b.replace(batch, bytes(len(batch)), 1),
         "changed linked batch"),
    ]
    for name in ("cases.rs", "selfcheck.rs", "kernel.o", "main.rs"):
        changes.append((name, name, lambda b: b + b"\n", "changed input " + name))
    rejected = []
    with TemporaryDirectory(prefix="delta-checks-") as tmp:
        for label, name, edit, reason in changes:
            folder = Path(tmp) / label
            shutil.copytree(out, folder)
            path = folder / name
            original = path.read_bytes()
            updated = edit(original)
            require(updated != original, "ineffective control " + label)
            path.write_bytes(updated)
            manifest_path = folder / "manifest.json"
            data = json.loads(manifest_path.read_bytes())
            data["files"][name] = digest(path)
            mixes.write(manifest_path, data)
            try:
                replay(base, fixture, folder)
            except ValueError as exc:
                require(str(exc).startswith(reason), f"unexpected rejection for {label}: {exc}")
                rejected.append(label)
            else:
                raise ValueError("accepted changed " + label)
    return rejected


if __name__ == "__main__":
    import delta

    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("base", type=Path, help="primary delta benchmark")
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--replay", type=Path)
    p.add_argument("--controls", action="store_true", help="test altered copies without running them")
    args = p.parse_args()
    action = run if args.out else replay
    fixture = delta.fixture(args.base)
    folder = args.out or args.replay
    report = action(args.base, fixture, folder)
    if args.controls:
        report["rejected"] = controls(args.base, fixture, folder)
    print(json.dumps(report, indent=2, sort_keys=True))
