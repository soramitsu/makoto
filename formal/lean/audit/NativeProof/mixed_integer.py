"""Compare recursive Ukehi integer terms with the executable typed lowering model."""

import json
import os
import subprocess
import tempfile
from pathlib import Path

from scalar_dag import scalar_forms

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FORMAL = HERE.parents[1]
LOWER = ROOT / "crates/kamotsu/src/native_proof/lower.rs"


def lit(n):
    return ("lit", n)


def var(i):
    return ("var", i)


x, y, z, local, inner = (var(i) for i in range(5))
MAX = 2**127 - 1
MIN = -(2**127)
CASES = [
    lit(0), lit(MAX), lit(MIN), lit(MAX+1), var(5), x, ("neg", z),
    ("add", z, ("sub", x, y)), ("sub", x, y), ("sub", lit(0), z),
    ("mul", lit(7), x), ("mul", z, lit(-3)), ("mul", x, y),
    ("mul", ("sub", z, z), x),
    ("bind", 3, x, ("sub", local, y)),
    ("bind", 3, ("neg", x), ("bind", 4, ("add", local, y), ("mul", lit(3), inner))),
    ("bind", 0, z, x), ("bind", 3, lit(1), ("bind", 3, lit(2), local)),
    ("add", ("bind", 3, lit(4), local), local),
    ("add", ("bind", 3, x, local), ("bind", 3, y, local)),
    ("neg", lit(MIN)), ("add", lit(MAX), lit(1)),
    ("mul", lit(MAX), ("add", z, z)), ("sub", lit(MIN), lit(1)),
]

MUTATIONS = [
    ("scale(a, -1)?", "scale(a, 1)?", "negation"),
    ("Op::Sub => Ok(Value::Int(combine(a, &b, i128::checked_sub)?))",
     "Op::Sub => Ok(Value::Int(combine(b, &a, i128::checked_sub)?))", "subtraction order"),
    ("scale(b, a[0])?", "scale(b, 1)?", "left scalar"),
    ("scale(a, b[0])?", "scale(a, 1)?", "right scalar"),
    ("|| self.bound.contains_key(&binder.id)", "|| false", "global name collision"),
    ("self.locals.remove(&binder.id);", "/* retain completed binding */", "lexical restoration"),
    ("let a = self.term(left, child)?;\n                let b = self.term(right, child)?;",
     "let b = self.term(right, child)?;\n                let a = self.term(left, child)?;", "evaluation order"),
]


def term(expr, rust):
    op, *args = expr
    if op == "var":
        return f"ids[{args[0]}].var()" if rust else f"(.var {args[0]})"
    if op == "lit":
        # Ukehi integer literals may exceed i128, including on rejection cases.
        return (f'Term::Int("{args[0]}".parse().unwrap())' if rust else f"(.lit ({args[0]}))")
    if op == "neg":
        arg = term(args[0], rust)
        return f"Term::Neg(Box::new({arg}))" if rust else f"(.neg {arg})"
    if op == "bind":
        binder, rhs, body = args
        a, b = term(rhs, rust), term(body, rust)
        return (f"Term::Let(ids[{binder}].clone(),Carrier::Int,Box::new({a}),Box::new({b}))"
                if rust else f"(.bind {binder} {a} {b})")
    a, b = (term(t, rust) for t in args)
    return f"infix(Op::{op.capitalize()}, {a}, {b})" if rust else f"(.bin .{op} {a} {b})"


RUST_DRIVER = """
pub(super) fn observe() {
    use ukehi::term::{infix, Bv};
    let ids: Vec<_> = (0..6).map(|n| Bv::new(format!("b{n}"))).collect();
    let expressions = vec![CASES];
    for expr in expressions {
        let mut ctx = Lowering {
            width: 4,
            bound: (0..3).map(|i| (ids[i].id, (i, Sort::Int))).collect(),
            locals: BTreeMap::new(), columns: BTreeMap::new(), length_facts: vec![],
            formulas: vec![], interned: HashMap::new(), terms: 0,
        };
        match ctx.term(&expr, 0) {
            Ok(Value::Int(row)) => {
                let mut ids: Vec<_> = ctx.columns.iter().map(|(position, (column, _))|
                    (*column, *position)).collect();
                ids.sort_unstable();
                let positions: Vec<_> = ids.iter().map(|(_, position)| *position).collect();
                println!("{positions:?}|{row:?}");
            }
            _ => println!("open"),
        }
    }
}
"""

LEAN_DRIVER = """
import audit.NativeProof.MixedInteger
open NativeProof NativeProof.MixedInteger
private def bound (i : Nat) : Option (Nat × BinderRead.Kind) :=
  if i < 3 then some (i,.int) else none
def main : IO Unit := do
  let expressions : List Expr := [CASES]
  for expr in expressions do
    match compile bound 64 (fun _ => none) (BinderTrace.initial 3 64) expr with
    | some (s,row) => IO.println s!"{s.used}|{row}"
    | none => IO.println "open"
"""


def main():
    source = LOWER.read_text()
    scalar_forms(source)
    source = source[:source.index("fn directions(")].replace("//!", "//")
    cases = ",\n".join(term(t, True) for t in CASES)
    driver = RUST_DRIVER.replace("CASES", cases)
    variants = [(source, "production")]
    for old, new, description in MUTATIONS:
        if source.count(old) != 1:
            raise ValueError(f"review changed Rust {description}")
        variants.append((source.replace(old, new), description))
    modules = [f"mod m{i} {{\n{body}\n{driver}\n}}" for i, (body, _) in enumerate(variants)]
    runs = "\n".join(f"m{i}::observe();" for i in range(len(variants)))
    cargo = subprocess.check_output(["cargo", "build", "--locked", "--offline", "-p", "ukehi",
                                     "--message-format=json"], cwd=ROOT, text=True)
    libraries = {msg["target"]["name"]: Path(file) for line in cargo.splitlines()
                 if (msg := json.loads(line))["reason"] == "compiler-artifact"
                 for file in msg["filenames"] if file.endswith(".rlib")}
    with tempfile.TemporaryDirectory(prefix="mixed-integer-") as tmp:
        work = Path(tmp)
        (work/"terms.rs").write_text("#![allow(unused_imports, dead_code)]\n"+
                                     "\n".join(modules)+"\nfn main(){\n"+runs+"\n}\n")
        subprocess.run(["rustc", "--edition=2021", "-Dwarnings", str(work/"terms.rs"),
                        "--extern", f"ukehi={libraries['ukehi']}", "-L", f"dependency={libraries['makoto_base'].parent}",
                        "-o", str(work/"terms")], check=True)
        observed = subprocess.check_output([work/"terms"], text=True).splitlines()
        cases = ",\n".join(term(t, False) for t in CASES)
        (work/"Terms.lean").write_text(LEAN_DRIVER.replace("CASES", cases))
        lean = subprocess.check_output(["lake", "env", "which", "lean"], cwd=FORMAL, text=True).strip()
        paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=FORMAL,text=True).strip()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, [os.getenv("LEAN_PATH"), paths])))
        model = subprocess.check_output([lean, "-DwarningAsError=true", "--run", str(work/"Terms.lean")],
                                        cwd=FORMAL, env=env, text=True).splitlines()
    if len(model) != len(CASES) or len(observed) != len(CASES)*len(variants):
        raise ValueError("incomplete integer observations")
    for i, (_, name) in enumerate(variants):
        values = observed[i*len(CASES):(i+1)*len(CASES)]
        if (values == model) != (i == 0):
            differences = [(j, a, b) for j,(a,b) in enumerate(zip(values,model)) if a != b]
            raise ValueError(f"unexpected {name} comparison: {differences}")
    print(f"Matched {len(CASES)} typed integer terms and distinguished {len(MUTATIONS)} compiled mutations.")


if __name__ == "__main__":
    main()
