"""Compare sparse and mixed goal fixtures with production lowering and the embedded witness checker."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from mixed_compare_cases import check_cases

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
LOWER = ROOT / "crates/kamotsu/src/native_proof/lower.rs"
PREFIX = LOWER.with_name("lower_prefix.rs")
CONTROLS = (
    ("omitted list root", "omitted.get_or_insert_with(|| reason.to_owned());",
     "ctx.length_facts.clear(); omitted.get_or_insert_with(|| reason.to_owned());", "signed roots"),
    ("inverted length", "ctx.length_facts.iter().map(|&id| (id, true))",
     "ctx.length_facts.iter().map(|&id| (id, false))", "signed roots"),
    ("allocation order", "for branch in &mut branches {",
     "let mut columns = columns; columns.sort_unstable(); for branch in &mut branches {", "column order"),
    ("invalid premise", "Err(msg) => return Err(msg)", "Err(_) => continue", "invalid premise was omitted"),
    ("nonlinear product accepted", 'Op::Mul => unsupported("unsupported nonlinear integer product")',
     "Op::Mul => Ok(Value::Int(self.constant(0)))", "nonlinear product omission"),
    ("visited skipped operand", "let a = self.term(left, child)?;",
     '''let a = match self.term(left, child) {
         Err(e @ LowerError::Unsupported("unsupported nonlinear integer product")) => {
             self.term(right, child)?; return Err(e);
         }
         result => result?,
     };''', "unvisited comparison operand"),
    ("overflow omitted", "x.checked_mul(n).ok_or(OVERFLOW)?",
     'x.checked_mul(n).ok_or(LowerError::Unsupported("scale range"))?', "product overflow must reject"),
    ("exclusive term limit", "self.terms > MAX_TERMS", "self.terms >= MAX_TERMS", "product visit limit"),
    ("exclusive depth limit", "depth > MAX_DEPTH", "depth >= MAX_DEPTH", "product visit limit"),
)

def observer_libraries():
    cmd = ["cargo", "build", "--offline", "--locked", "-p", "ukehi", "-p", "makoto-front",
           "-p", "makoto-interp", "--message-format=json"]
    names = {"ukehi", "makoto_front", "makoto_interp", "makoto_core"}
    libraries = {}
    for line in subprocess.check_output(cmd, cwd=ROOT, text=True).splitlines():
        entry = json.loads(line)
        if entry["reason"] == "compiler-artifact" and entry["target"]["name"] in names:
            libraries[entry["target"]["name"]] = next(Path(p) for p in entry["filenames"] if p.endswith(".rlib"))
    if libraries.keys() != names:
        raise ValueError("missing production observer dependency")
    return libraries


def compare_mixed(area, observations):
    all_records = [json.loads(line) for line in observations.splitlines()]
    records = [r for r in all_records if "c" in r]
    if [record["c"] for record in records] != [1, -1]:
        raise ValueError("missing mixed comparison fixture")
    assertions = ["import audit.NativeProof.MixedGoalCases", "open NativeProof.MixedGoal.Cases"]
    for r, theorem in zip(records, ["positive", "negative"]):
        # The theorem's type fixes the original Lean observation, including
        # every matrix and limb result. The RHS here comes from Rust stdout.
        values = json.dumps(r["verdicts"])
        assertions.append(f"example : observe ({r['c']}) = some ({r['width']},{r['rows']},{values}) := {theorem}")
    check_cases(HERE.parents[1], area, "ObservedMixedGoals", "\n".join(assertions) + "\n")
    products = [r for r in all_records if "product" in r]
    limits = [r for r in all_records if "budget" in r]
    if len(all_records) != len(records) + len(products) + len(limits):
        raise ValueError("unrecognized observation")
    if [r["product"] for r in products] != list(range(6)) or [r["budget"] for r in limits] != list(range(4)):
        raise ValueError("missing product fixture")
    cases = [(HERE / "mixed_product_observed.lean.in").read_text()]
    for r in products:
        fields = ("width", "included", "positions", "columns", "rows", "verdicts", "selected", "terms")
        result = "none" if r["product"] == 4 else "some (" + ",".join(json.dumps(r[k]) for k in fields) + ")"
        if r["product"] == 4 and r["result"] is not None:
            raise ValueError("unexpected product overflow result")
        cases.append(f"example : observe {r['product']} = {result} := by cbv")
        if r["product"] in (1, 2):
            xs = [0, 1 if r["product"] == 1 else -1, 0]
            for branch in r["rows"]:
                cases.append(f"example (ws : List Nat) : Limbs.limbCertifies "
                             f"(({branch} : List (List Int)).map Prefix.rowOf) ws {len(xs)} = false := "
                             f"noWeights _ {xs} (by decide +kernel) ws")
    for r in limits:
        result = "none" if r["terms"] is None else f"some {r['terms']}"
        cases.append(f"example : budget {r['budget']} = {result} := by decide +kernel")
    check_cases(HERE.parents[1], area, "ObservedProductGoals", "\n".join(cases) + "\n")


def check(actual, prefix, observer, libraries, controls):
    with tempfile.TemporaryDirectory(prefix="makoto-sparse-rust-") as folder:
        area = Path(folder)
        src, binary = area / "observe.rs", area / "observe"
        # Read the final counter through the test-only graph hook in the observer copy.
        hook = "ctx.columns.keys().copied(), &branches);"
        if actual.count(hook) != 1:
            raise ValueError("review the production graph-observation hook")
        actual = actual.replace(hook, "ctx.columns.keys().copied(), &branches, ctx.terms);")
        variants = [("original", actual, None)]
        for name, old, new, message in controls:
            if actual.count(old) != 1:
                raise ValueError(f"review the mutation site for {name}")
            variants.append((name, actual.replace(old, new), message))
        for name, lower, message in variants:
            kernel_path = json.dumps(str(LOWER.with_name("kernel.rs")))
            src.write_text("#![allow(dead_code,unused_imports)]\n" + f"#[path={kernel_path}] mod kernel;\n" + "mod lower {\n" + lower.replace("//!", "//") +
                           "\n}\nmod lower_prefix {\n" + prefix.replace("//!", "//") + "\n}\n" + observer)
            crates = [arg for name,path in libraries.items() for arg in ("--extern", f"{name}={path}")]
            deps = libraries["makoto_core"].parent
            subprocess.run(["rustc", "--edition=2021", "--cfg", "test", "-Dwarnings", src, *crates,
                            "-L", f"dependency={deps}", "-o", binary], check=True)
            run = subprocess.run([binary], capture_output=True, text=True)
            if message is None:
                if run.returncode:
                    raise ValueError(run.stderr)
                compare_mixed(area, run.stdout)
                print("Both sparse matrices, signed roots, and column permutations matched. Both mixed goals "
                      "matched the original width, every row and the all-ones embedded-kernel verdict.", flush=True)
                print("Six product goals matched on retained premises, sorted declarations, physical columns, "
                      "every matrix, kernel verdicts, cumulative term visits and hard overflow refusal.", flush=True)
                print("Product goals matched at 4096 and 4097 term visits and at depths 128 and 129.", flush=True)
            elif run.returncode == 0 or message not in run.stderr:
                raise ValueError(f"missing expected rejection for {name}: {run.stderr}")
            else:
                print(f"Compiled control rejected: {name}", flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutations", action="store_true")
    options = parser.parse_args()
    src = LOWER.read_text()
    end = src.index("\n#[cfg(test)]\nmod tests {")
    check(src[:end], PREFIX.read_text(), (HERE/"sparse_goal.rs").read_text(), observer_libraries(),
          CONTROLS if options.mutations else ())

if __name__ == "__main__":
    main()
