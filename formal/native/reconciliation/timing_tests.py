"""Exercise the timing replay with altered archives and hand-computed trials."""

import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import timing
else:
    import timing


def check(path: Path) -> dict:
    manifest = json.loads((path / "manifest.json").read_bytes())
    timing.check(path, manifest)
    raw = (path / "trials.csv").read_bytes()
    log = (path / "measurement.log").read_bytes()
    changed = 0
    with TemporaryDirectory() as tmp:
        root = Path(tmp)

        def replay(csv=raw, output=log, **metadata):
            # Refresh both hashes so semantic mutations exercise the reader.
            files = {}
            for name, data in (("trials.csv", csv), ("measurement.log", output)):
                (root / name).write_bytes(data)
                files[name] = hashlib.sha256(data).hexdigest()
            return timing.check(root, {**manifest, "files": files, **metadata})

        def reject(reason, **changes):
            nonlocal changed
            try:
                replay(**changes)
            except ValueError as exc:
                if reason not in str(exc):
                    raise
                changed += 1
            else:
                raise ValueError(f"accepted timing mutation for {reason}")

        reject("digest", files={})
        reject("format", format=True)
        reject("samples", samples=0)
        reject("samples", samples=7)
        reject("samples", samples=float(manifest["samples"]))
        reject("sample count", samples=manifest["samples"] + 6)
        reject("thread_cpu", thread_cpu=1)
        reject("clock columns", thread_cpu=not manifest["thread_cpu"])
        reject("manifest exit", exit=False)
        reject("manifest exit", exit=2 - manifest["exit"])
        reject("sample count", csv=raw[:-1])
        reject("line count", output=log + b"\n")
        reject("self-check", output=log.replace(b"0 mismatches", b"1 mismatches"))

        lines = raw.splitlines(keepends=True)
        header, trial = lines[:2]
        reject("number", csv=header + lines[1] + lines[1] + b"".join(lines[3:]))
        reject("clock columns", csv=raw.replace(b"makoto_ns", b"rust_columns_ns", 1))
        mutations = [
            (0, b"01", "number"), (1, b"MRC", "order"), (2, b"100001", "receipt"),
            (3, b"0", "nanoseconds"), (4, b"-12", "nanoseconds"),
            (5, b"7.0", "nanoseconds"), (3, b"1e9", "nanoseconds"),
            (4, b"9007199254740993", "nanoseconds"), (5, b"01", "nanoseconds"),
            (3, b"1,1", "column count"),
        ]
        if manifest["thread_cpu"]:
            mutations.append((8, b"0", "nanoseconds"))
        for col, value, reason in mutations:
            fields = trial.rstrip(b"\n").split(b",")
            fields[col] = value
            reject(reason, csv=header + b",".join(fields) + b"\n" + b"".join(lines[2:]))
        # Change every trial's Makoto duration, preserving the schedule and log.
        rows = [line.split(b",") for line in lines[1:]]
        for row in rows:
            row[3] = b"1000000000000"
        reject("line 13", csv=header + b"".join(b",".join(row) for row in rows))
        output = log.splitlines(keepends=True)
        for i in range(10, len(output)):
            mutated = output.copy()
            mutated[i] = mutated[i].replace(b" ", b"_", 1)
            reject(f"line {i + 1} ", output=b"".join(mutated))

        # Exactly half of trials beat Rust columns. A positive median of the
        # paired ratios (1.5, versus 2 / 1.5 unpaired) alone must fail the gate.
        preamble = b"".join(output[:10]) + b"6 samples x 1000000 receipts, 65535 rows per full chunk\n" + output[11]
        wall = b"""trial,order,receipts,makoto_ns,rust_columns_ns,rust_receipts_ns
1,MCR,1000000,2000000,1000000,4000000
2,CRM,1000000,1000000,1000000,4000000
3,RMC,1000000,1000000,1000000,4000000
4,MRC,1000000,2000000,4000000,4000000
5,RCM,1000000,2000000,4000000,4000000
6,CMR,1000000,1000000,3000000,4000000
"""
        tied = preamble + b"""Makoto: median 1.500 wall ns/receipt
Rust columns: median 2.000 wall ns/receipt
Rust receipts: median 4.000 wall ns/receipt
Makoto vs Rust columns: median paired speedup 1.500000x, faster 3/6
  median above 1.0 in 1/1 balanced cycles
Makoto vs Rust receipts: median paired speedup 3.000000x, faster 6/6
  median above 1.0 in 1/1 balanced cycles
"""
        result = replay(wall, tied, samples=6, thread_cpu=False, exit=2)
        if result["faster"] or "thread_cpu" in result:
            raise ValueError("unexpected result for a tied wall-only comparison")
        reject("manifest exit", csv=wall, output=tied, samples=6, thread_cpu=False, exit=0)

        # One ns of difference rounds away in the transcript. The raw times
        # must win even if CPU and Rust receipts favor the other implementation.
        dual = wall.splitlines()[0] + b",makoto_cpu_ns,rust_columns_cpu_ns,rust_receipts_cpu_ns\n"
        for row in wall.splitlines()[1:]:
            dual += b",".join(row.split(b",")[:3]) + b",3000000,3000001,1500000,2000000,1000000,2000000\n"
        rounded = preamble + b"""Makoto: median 3.000 wall ns/receipt
Rust columns: median 3.000 wall ns/receipt
Rust receipts: median 1.500 wall ns/receipt
Makoto vs Rust columns: median paired speedup 1.000000x, faster 6/6
  median above 1.0 in 1/1 balanced cycles
Makoto vs Rust receipts: median paired speedup 0.500000x, faster 0/6
  median above 1.0 in 0/1 balanced cycles
Thread CPU time (diagnostic only)
Makoto: median 2.000 thread CPU ns/receipt
Rust columns: median 1.000 thread CPU ns/receipt
Rust receipts: median 2.000 thread CPU ns/receipt
Makoto vs Rust columns: median paired speedup 0.500000x, faster 0/6
  median above 1.0 in 0/1 balanced cycles
Makoto vs Rust receipts: median paired speedup 1.000000x, faster 0/6
  median above 1.0 in 0/1 balanced cycles
"""
        result = replay(dual, rounded, samples=6, thread_cpu=True, exit=0)
        if not result["faster"] or result["wall"]["rust_columns"]["median_paired_speedup"] <= 1:
            raise ValueError("lost a speedup rounded to 1.0")
        reject("manifest exit", csv=dual, output=rounded, samples=6, thread_cpu=True, exit=2)
    return {"timing_mutations": changed, "synthetic_runs": 2}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    print(json.dumps(check(parser.parse_args().archive), sort_keys=True))
