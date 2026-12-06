"""Compare metered scoped visits and whole-goal boundary behavior with production Rust."""

import argparse
from pathlib import Path
import re
import tempfile

from evidence_decoder import inner, item, require
from mixed_compare_cases import check_cases, run_ukehi_observer

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1]
ROOT = HERE.parents[3]
SOURCE = ROOT / "crates/kamotsu/src/native_proof"

# A near-full count distinguishes refusal at entry, after the initializer, and in the body.
CASES = [(k, count, depth) for k in range(6)
         for count, depth in [(0, 0), (4091, 0), (4092, 0), (4093, 0), (4094, 0),
                              (4095, 0), (4096, 0), (0, 126), (0, 127), (0, 128), (0, 129)]]
GOALS = ["complete", "omitted", "limit", "limit", "complete",
         "complete", "limit", "limit", "complete", "limit"]
MUTATIONS = {
    "count": ("self.terms > MAX_TERMS", "self.terms >= MAX_TERMS"),
    "depth": ("depth > MAX_DEPTH", "depth >= MAX_DEPTH"),
    "child": ("let child = depth + 1;", "let child = depth;"),
    "reset": ("let result = ctx.hypothesis(&hyp.term);",
              "ctx.terms = 0; let result = ctx.hypothesis(&hyp.term);"),
    "eq_depth": ("let left = self.term(left, 1)?;", "let left = self.term(left, 0)?;"),
    "omit_limit": ('return Err("native proof limit: term count or depth".into());',
                   'return unsupported("native proof limit: term count or depth");'),
}

LEAN = """import audit.NativeProof.ScopedVisits
open NativeProof NativeProof.ScopedVisits NativeProof.BinderRead NativeProof.DirectLet

def fixture : Nat → Expr
  | 0 => .var 0
  | 1 => .letE 2 (.list 0) (.var 0) (.var 2)
  | 2 => .letE 2 (.list 0) (.var 0) .unsupported
  | 3 => .letE 2 (.list 0) (.var 0) (.letE 3 .int (.var 1) (.var 2))
  | 4 => .letE 2 .int (.var 0) (.var 1)
  | _ => .letE 2 (.list 0) .unsupported (.var 1)

def inputs : Bound
  | 0 => some (1,.list 0)
  | 1 => some (0,.int)
  | _ => none

def observed (k count depth : Nat) : Nat × List Nat × List Nat × Int := Id.run do
  let (endCount,s,result) := meter (visits inputs 64 (fun _ => none) (BinderTrace.initial 2 64)
    depth (fixture k)) count
  let status : Int := match result with
    | none => -3 | some (.error .invalid) => -2 | some (.error .unsupported) => -1
    | some (.ok (.list _ _)) => 1 | _ => 0
  return (endCount,s.used,s.lengths,status)
"""


def check_entry(lower):
    model = (HERE / "ScopedVisits.lean").read_text()
    for rust, lean in (("MAX_TERMS", "maxTerms"), ("MAX_DEPTH", "maxDepth")):
        actual = re.search(rf"const {rust}: usize = ([0-9_]+);", lower)
        expected = re.search(rf"def {lean} : Nat := (\d+)", model)
        if not actual or not expected or int(actual[1]) != int(expected[1]):
            raise ValueError(f"review the production and modeled {rust} bound")
    require(inner(item(lower, "visit")), """
        self.terms += 1;
        if self.terms > MAX_TERMS || depth > MAX_DEPTH {
            return Err("native proof limit: term count or depth".into());
        }
        Ok(())
    """)
    require(inner(item(lower, "term")).split("match t {", 1)[0],
            "self.visit(depth)?; let child = depth + 1;")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--mutations", action="store_true")
    args = cli.parse_args()
    lower = (SOURCE / "lower.rs").read_text()
    check_entry(lower)
    variants = {"baseline": lower}
    if args.mutations:
        for name, (old, replacement) in MUTATIONS.items():
            if lower.count(old) != 1:
                raise ValueError(f"update {name} for the changed lowering source")
            variants[name] = lower.replace(old, replacement)

    with tempfile.TemporaryDirectory(prefix="makoto-scoped-visits-") as tmp:
        root = Path(tmp)
        for name in ("lower_prefix", "search"):
            (root / (name + ".rs")).write_text((SOURCE / (name + ".rs")).read_text())
        observer = (HERE / "scoped_visits.rs").read_text()
        modules = []
        for name, body in variants.items():
            directory = root / name
            directory.mkdir()
            (directory / "lower.rs").write_text(body + "\n" + observer)
            for support in ("lower_prefix", "search"):
                (directory / (support + ".rs")).symlink_to(root / (support + ".rs"))
            modules.append(f"mod {name} {{ pub mod lower; mod lower_prefix; mod search; }}")
        calls = [f"{name}::lower::exercise(&{CASES});" for name in variants]
        code = "\n".join(["#![allow(dead_code, unused_imports)]", *modules, "fn main() {", *calls, "}"])
        lines = run_ukehi_observer(ROOT, root, code)
        size = len(CASES) + len(GOALS)
        if len(lines) != size * len(variants) or lines[len(CASES):size] != GOALS:
            raise ValueError(f"unexpected whole-goal boundary results: {lines[len(CASES):size]}")
        checks = [f"example : observed {k} {n} {d} = {actual} := by decide +kernel"
                  for (k, n, d), actual in zip(CASES, lines)]
        check_cases(FORMAL, root, "ScopedVisitsObserved", LEAN + "\n".join(checks) + "\n")
        for i, name in enumerate(variants):
            if i and lines[size*i:size*(i+1)] == lines[:size]:
                raise ValueError(f"{name} unexpectedly preserved every boundary observation")
        print(f"Matched {len(CASES)} scoped calls and {len(GOALS)} whole-goal production/search and replay pairs."
              f" Distinguished {len(variants)-1} compiled mutations.")


if __name__ == "__main__":
    main()
