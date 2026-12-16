#!/usr/bin/env python3
"""Run negative column-model proofs with the imports of a local qualification."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
EDITS = {
    "ColumnMemory": [
        ("endian", "b7 ++ b6 ++ b5", "b6 ++ b7 ++ b5"),
        ("offset", "address (address (base c) lo (wide c)) j (wide c)",
         "address (address (base c) lo (wide c)) (j + 1) (wide c)"),
        ("byteWidth", "0 < c && c < 7", "0 < c && c < 8"),
        ("columns", "← read64 m (p 4), ← read64 m (p 5)", "← read64 m (p 5), ← read64 m (p 4)"),
        ("shortRead", "let b7 ← m (offset p 7)", "let b7 ← m (offset p 6)"),
        ("spill", "⟨p, 96⟩", "⟨p, 88⟩"),
        ("overlap", "a.stop ≤ b.base.toNat ∨", "a.stop ≤ b.base.toNat + 1 ∨"),
        ("writeLane", "some (lane x (p.toNat - dst.toNat))",
         "some (lane x (p.toNat - dst.toNat + 1))"),
    ],
    "RecordMemory": [
        ("recordShort", "fits : p.toNat + 96 ≤ 2^64", "fits : p.toNat + 95 ≤ 2^64"),
        ("recordLimb", "| 8 => t.sh", "| 8 => t.sl"),
        ("recordLane", "lane (field t (wordOffset i)) (i % 8)", "lane (field t (wordOffset i)) (7 - i % 8)"),
        ("recordRead", "← get 80, ← get 88", "← get 80, ← get 80"),
        ("recordWrite", "write64 mem (offset p off) (field t off)", "write64 mem (offset p off) (field t 0)"),
        ("recordSlot", "64, 72, 80, 88]", "64, 72, 80, 80]"),
        ("recordPair", "(offset p (k + 8)) y", "(offset p k) y"),
        ("recordBank", "scalar ctx (cpu.stores (wordOffset i))", "scalar ctx (cpu.stores 0)"),
    ],
    "ByteBatch": [
        ("inclusive", "if i.toNat < count.toNat", "if i.toNat ≤ count.toNat"),
        ("missingGuard", "if i.toNat < count.toNat then readRow m base lo i else none",
         "readRow m base lo i"),
        ("wrongRow", "then readRow m base lo i", "then readRow m base lo (i + 1)"),
        ("wrongColumnStart", "then readRow m base lo i", "then readRow m base 0 i"),
        ("wrongAccumulator", "loop w slice i t r", "loop w slice i initial r"),
    ],
}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean-bin", type=Path, required=True)
    p.add_argument("--imports", type=Path, required=True, help="locally built payment qualification")
    p.add_argument("--output", type=Path, required=True)
    args = p.parse_args()
    out = args.output.absolute()
    out.mkdir()
    env = dict(os.environ, LEAN_PATH=str(args.imports.absolute()))
    lean = args.lean_bin.absolute() / "lean"

    def check(module, name, text, negative):
        path = out / (name + ".lean")
        path.write_text(text, encoding="utf-8")
        result = subprocess.run([lean, "-j1", "-s65536", "-DautoImplicit=false", path.name],
                                cwd=out, env=env, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        log = result.stdout
        (out / (name + ".log")).write_text(log, encoding="utf-8")
        errors = [s for s in log.splitlines() if ": error:" in s]
        if result.returncode != int(negative) or bool(errors) != negative:
            raise ValueError("unexpected proof outcome for " + name)
        if errors and not all(line.startswith(path.name + ":") and int(line.split(":")[1]) > 2
                              for line in errors):
            raise ValueError("unexpected import error for " + name)
        return {"name": name, "module": module, "source_sha256": sha256(path.read_bytes()).hexdigest(),
                "rejected": negative, "first_error": errors[0] if errors else None}

    results = []
    with ThreadPoolExecutor(max_workers=2) as pool:
        for module, edits in EDITS.items():
            text = (HERE / (module + ".lean")).read_text(encoding="utf-8")
            if text != (args.imports / (module + ".lean")).read_text(encoding="utf-8"):
                raise ValueError("different proof source " + module)
            results.append(check(module, "Original" + module, text, False))
            jobs = []
            for name, old, new in edits:
                if text.count(old) != 1 or old == new:
                    raise ValueError("changed proof anchor " + name)
                jobs.append(pool.submit(check, module, name, text.replace(old, new), True))
            results.extend(job.result() for job in jobs)
    (out / "report.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(len(EDITS), "original modules accepted,", sum(t["rejected"] for t in results), "edits rejected")


if __name__ == "__main__":
    main()
