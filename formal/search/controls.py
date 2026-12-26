#!/usr/bin/env python3
"""Check that the search finds planted defects.

Each control copies the source tree, changes one place in the validator, of the goal
translation or of the C back end, builds the compiler and searches until a program is proved and then
fails, or prints something else when compiled.
A control that finds nothing within its seeds fails: the search would miss such a defect.

    python3.12 -B formal/search/controls.py --work DIR [--only NAME ...]
"""
import argparse, json, shutil, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
NATIVE = "crates/kamotsu/src/native_proof/"
BACK = "crates/makoto-cgen/src/"
# name: (file, original line, changed line, family, number of seeds)
CONTROLS = {
    "stale-check": ("crates/makoto-validate/src/validate.rs", "let hit = |p: &Place| may_contain(q, p) && !(keeps && p.proj.len() == q.proj.len());",
                    "let hit = |p: &Place| is_prefix(q, p) && !(keeps && p.proj.len() == q.proj.len());", "data", 4000),
    "strict-quotient": (NATIVE + "division.rs", "            le(product.clone(), n.clone()),", "            lt(product.clone(), n.clone()),", "arithmetic", 400),
    "remainder-sign": (NATIVE + "truncation.rs", "add(imp(le(int(0), x.clone()), le(int(0), r.clone())));", "add(le(int(0), r.clone()));", "arithmetic", 800),
    "signed-full-mask": (NATIVE + "masks.rs", "if (m + 1).count_ones() == 1 && (!sign || m < modulus / 2) =>", "if (m + 1).count_ones() == 1 =>", "arithmetic", 2000),
    "or-of-bounds": (NATIVE + "ranges.rs", "a.hi.zip(b.hi).map(|(x, y)| x.max(y))", "a.hi.zip(b.hi).map(|(x, y)| x.min(y))", "arithmetic", 2000),
    "read-after-update": (NATIVE + "ranges.rs", "old.hull(self.bounds(v, d + 1))", "{ let _ = old; self.bounds(v, d + 1) }", "collections", 800),
    "spread-write": (NATIVE + "reads.rs", "                self.relation(Op::Eq, at.clone(), i.clone()),\n                self.in_bounds(base, at),",
                     "                self.relation(Op::Le, at.clone(), i.clone()),\n                self.in_bounds(base, at),", "collections", 400),
    "dropped-offset": (NATIVE + "reads.rs", "let at = infix(Op::Add, start, i.clone());", "let at = { let _ = start; i.clone() };", "collections", 400),
    "narrow-group": (BACK + "slice_sum.rs", "let bits = 2 * plan.input.bits();", "let bits = plan.input.bits();", "compiled", 400),
    "swapped-count": (BACK + "integer_count.rs", "let (lhs, rhs) = if plan.element_first {", "let (lhs, rhs) = if !plan.element_first {", "compiled", 400),
    "unsigned-shift": (BACK + "integer.rs", 'Shr => format!("mk_i_shr({lhs}, {rhs}, {width}, {signed})"),', 'Shr => format!("mk_i_shr({lhs}, {rhs}, {width}, 0)"),', "compiled", 400),
}


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--only", nargs="+", choices=CONTROLS)
    p.add_argument("--jobs", type=int, default=8)
    p.add_argument("--step", type=int, default=100, help="seeds between two looks at the result")
    a = p.parse_args()
    source, target = a.work.resolve() / "source", a.work.resolve() / "target"
    shutil.rmtree(source, ignore_errors=True)
    source.mkdir(parents=True)
    for name in ("Cargo.toml", "Cargo.lock", "crates", "std", "examples", "formal", "kotowari", "docs"):
        item = ROOT / name
        if item.is_dir():
            shutil.copytree(item, source / name, symlinks=True, ignore=shutil.ignore_patterns(".lake", "target", "__pycache__"))
        else:
            shutil.copy2(item, source / name)
    missed = []
    for name in a.only or CONTROLS:
        file, old, new, family, seeds = CONTROLS[name]
        path = source / file
        text = path.read_text()
        if text.count(old) != 1:
            sys.exit(f"{name}: expected one occurrence of the original line in {file}, found {text.count(old)}")
        path.write_text(text.replace(old, new))
        try:
            subprocess.run(["cargo", "build", "--release", "--locked", "--offline", "-q", "-p", "kamotsu", "-p", "makotoc"], cwd=source, env={**__import__("os").environ, "CARGO_TARGET_DIR": str(target)}, check=True, stderr=subprocess.DEVNULL)
        finally:
            path.write_text(text)
        found = None
        for first in range(0, seeds, a.step):
            out = a.work / f"{name}.json"
            out.unlink(missing_ok=True)
            subprocess.run([sys.executable, "-B", str(Path(__file__).with_name("search.py")), "--compiler", str(target / "release/kamotsu"), "--family", family,
                            *(["--driver", str(target / "release/makotoc")] if family == "compiled" else []),
                            "--seeds", str(first), str(min(seeds, first + a.step)), "--jobs", str(a.jobs), "--report", str(out)], stdout=subprocess.DEVNULL)
            faults = [f for f in json.loads(out.read_text())["findings"] if f["kind"].startswith("fault")]
            if faults:
                found = (faults[0], first + a.step)
                break
        if found:
            print(f"{name}: found within {found[1]} seeds: seed {found[0]['seed']}: {found[0]['kind']}: {found[0]['message'][:160]}", flush=True)
        else:
            print(f"{name}: NOT found in {seeds} seeds", flush=True)
            missed.append(name)
    return 1 if missed else 0


if __name__ == "__main__":
    sys.exit(main())
