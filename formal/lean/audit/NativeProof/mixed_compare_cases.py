"""Compare production integer-comparison graphs and overflow refusals with Lean."""

import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1]
ROOT = FORMAL.parents[1]
MIN = -(2**127)
MAX = 2**127 - 1
PAIRS = [
    ([0,0,0],[0,0,0]), ([0,1,0],[0,0,0]), ([1,2,0],[3,-2,0]),
    ([7,-4,-8],[-2,-2,-4]), ([1,0,1],[1,0,1]), ([MIN,0,0],[0,0,0]),
    ([0,MIN,0],[0,0,0]), ([0,0,0],[0,MIN,0]), ([MAX,0,0],[-1,0,0]),
    ([0,MAX,1],[0,-1,0]), ([MIN+1,0,-1],[1,0,0]), ([MAX,MIN,MIN],[MAX,0,0]),
]
OPS = ["Le","Gt","Ge","Lt","Eq","Ne"]

RUST = """
pub fn run() {
    let pairs: Vec<(Row,Row)> = vec![PAIRS];
    for (a,b) in pairs {
        for op in [Op::Le,Op::Gt,Op::Ge,Op::Lt,Op::Eq,Op::Ne] {
            let mut ctx = Lowering { width:3, bound:BTreeMap::new(), locals:BTreeMap::new(),
                columns:BTreeMap::new(), length_facts:vec![], formulas:vec![],
                interned:HashMap::new(), terms:0 };
            ctx.nonnegative(vec![0,1,0]);
            ctx.insert(Formula::Constant(true));
            let original = ctx.formulas.clone();
            match ctx.int_binary(op,a.clone(),b.clone()) {
                Err(LowerError::InvalidOrLimit(OVERFLOW)) => {
                    assert!(ctx.formulas == original && ctx.interned.len() == original.len());
                    println!("none");
                },
                Ok(Value::Prop(root)) => {
                    let nodes = ctx.formulas.iter().map(|n| match n {
                        Formula::Nonnegative(row) => format!("(.atom {:?})",row),
                        Formula::Constant(b) => format!("(.literal {b})"),
                        Formula::Not(i) => format!("(.neg {i})"),
                        Formula::And(i,j) => format!("(.binary .conj {i} {j})"),
                        Formula::Or(i,j) => format!("(.binary .disj {i} {j})"),
                        Formula::Iff(i,j) => format!("(.binary .equiv {i} {j})"),
                    }).collect::<Vec<_>>();
                    println!("some ({root}, [{}])",nodes.join(", "));
                },
                _ => panic!("wrong comparison result"),
            }
        }
    }
}
"""

LEAN = """import audit.NativeProof.MixedCompare
open NativeProof NativeProof.MixedCompare NativeProof.StructuralIntern NativeProof.ScalarNodes
private theorem normalize_atom (c : Int) (a : List Int) : AffineAtom.request c a =
    (if a.all (· == 0) then .literal (decide (0 ≤ c)) else
      .atom (let d := Lean.Omega.IntList.gcd a;
        if d ≤ 1 then c :: a else if d < 2^127 then
          c / (d : Int) :: a.map (fun x => x.tdiv (d : Int)) else (c::a).map AffineAtom.signQuotient)) := by
  simp [AffineAtom.request,AffineAtom.reduce,AffineAtom.scan_exact]
def initial : MixedCompare.Arena := Id.run do
  let a := (StructuralIntern.insert (empty _) (.atom [0,1,0])).1
  return (StructuralIntern.insert a (.literal true)).1
def observe (op : MixedCompare.Op) (a b : List Int) : Option (Nat × List (Node (List Int))) := do
  let (s,id) ← compareRows op initial a b
  return (id,s.nodes)
"""


def run_ukehi_observer(root, tmp, code):
    """Compile a standalone Rust observer against the checked-out Ukehi library."""
    cargo = subprocess.check_output(["cargo", "build", "--offline", "--locked", "-p", "ukehi",
                                     "--message-format=json"], cwd=root, text=True)
    libraries = {m["target"]["name"]: Path(p) for line in cargo.splitlines()
                 if (m := json.loads(line))["reason"] == "compiler-artifact"
                 for p in m["filenames"] if p.endswith(".rlib")}
    main = tmp / "visitor.rs"
    main.write_text(code)
    binary = tmp / "visitor"
    # The scoped and pruned observers compile production search.rs directly.
    # Supply exactly the BigInt crate from Ukehi's locked Cargo graph.
    subprocess.run(["rustc", "--edition=2021", "-Dwarnings", main, "--extern", "ukehi="+str(libraries["ukehi"]),
                    "--extern", "num_bigint="+str(libraries["num_bigint"]),
                    "-L", "dependency="+str(libraries["makoto_base"].parent), "-o", binary], check=True)
    return subprocess.check_output([binary], text=True).splitlines()


def compile_visitor(root, tmp, observer):
    """Build one instrumented copy of the production term visitor against Ukehi."""
    source = (root / "crates/kamotsu/src/native_proof/lower.rs").read_text()
    source = source[:source.index("fn directions(")].replace("//!", "//")
    return run_ukehi_observer(root, tmp, "#![allow(dead_code,unused_imports)]\nmod visitor {\n" + source
                              + observer + "\n}\nfn main(){visitor::run()}\n")


def check_cases(formal, tmp, name, code):
    unit = tmp / (name + ".lean")
    unit.write_text(code)
    env = os.environ.copy()
    env.setdefault("LEAN_PATH", str(formal / ".lake/build/lib/lean"))
    subprocess.run(["lean", "--root", tmp, "-DwarningAsError=true", "-o", unit.with_suffix(".olean"), unit],
                   cwd=formal, env=env, check=True)
    env["LEAN_PATH"] = os.pathsep.join([str(tmp), env["LEAN_PATH"]])
    subprocess.run(["leanchecker", name], cwd=formal, env=env, check=True)


def run():
    pairs = ",".join(f"(vec!{a},vec!{b})" for a,b in PAIRS)
    with tempfile.TemporaryDirectory(prefix="makoto-comparison-") as where:
        tmp = Path(where)
        results = compile_visitor(ROOT, tmp, RUST.replace("PAIRS", pairs))
        if len(results) != len(PAIRS)*len(OPS):
            raise ValueError("missing Rust comparison results")
        tests=[f"example : observe .{op.lower()} {a} {b} = {r} := by\n  simp only "
               f"[observe,compareRows,plan,baseRows,{'DirectEquality.eqRows' if op in ('Eq','Ne') else 'geRows'},normalize_atom]\n  decide"
               for ((a,b),op),r in zip(((p,k) for p in PAIRS for k in OPS),results)]
        check_cases(FORMAL, tmp, "MixedCompareCases", LEAN + "\n".join(tests) + "\n")
        print(f"{len(tests)} compiled Rust comparisons agreed on exact gate IDs and graphs or overflow refusal "
              f"({results.count('none')} overflows).")


if __name__=="__main__":
    run()
