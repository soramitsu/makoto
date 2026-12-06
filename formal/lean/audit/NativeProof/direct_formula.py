"""Compare complete graphs from Rust's logical term visitor to DirectFormula.lower."""

import argparse
import json
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1]
ROOT = FORMAL.parents[1]
LOWER = ROOT / "crates/kamotsu/src/native_proof/lower.rs"
MUTATIONS = (
    ("child order", "let a = self.term(left, child)?;\n                let b = self.term(right, child)?;",
     "let b = self.term(right, child)?;\n                let a = self.term(left, child)?;"),
    ("implication operand", "Formula::Or(self.insert(Formula::Not(a)), b)",
     "Formula::Or(self.insert(Formula::Not(b)), a)"),
    ("Boolean inequality", "let eq = self.insert(Formula::Iff(a, b));\n                Ok(Value::Prop(if op == Op::Ne {",
     "let eq = self.insert(Formula::Iff(a, b));\n                Ok(Value::Prop(if op == Op::Eq {"),
    ("conversion", "Ok(Value::Bool(self.term(&args[0], child)?.prop()?))",
     "let id = self.term(&args[0], child)?.prop()?; Ok(Value::Bool(self.insert(Formula::Not(id))))"),
)

# The initial graph has four distinct basis rows in the same order as
# locals a, b, c, d. Keep all operands typed, including the nested cases.
def expressions():
    a, b, c, d = range(4)
    p = ("imp", ("not", a), ("or", b, a))
    q = ("iff", ("and", b, ("not", a)), p)
    r = ("ne", ("decide", q), ("bnot", c))
    cases = [a, b, c, d, "true", "false", "btrue", "bfalse", ("not", a), ("bnot", c),
             ("decide", p), ("toBool", q), p, q, r, ("iff", r, ("eq", c, d))]
    for op in ("and", "or", "iff", "imp"):
        cases.extend([(op, ("not", a), ("not", b)), (op, q, q), (op, a, ("not", a)),
                      (op, "true", p), (op, p, "false")])
    for op in ("eq", "ne"):
        cases.extend([(op, c, d), (op, ("bnot", c), ("decide", r)), (op, c, "bfalse")])
    return cases


def term(e):
    """Print the same typed logical syntax in Ukehi Rust and in the audit."""
    if isinstance(e, int):
        tag = "prop" if e < 2 else "bool"
        return (f"ids[{e}].var()", f"(.var {e})", tag)
    if isinstance(e, str):
        tag = "bool" if e.startswith("b") else "prop"
        bit = e.removeprefix("b")
        rust = ("B" if tag == "bool" else "") + bit.title()
        return (f"Term::{rust}", f"(.{tag} {bit})", tag)
    op, x, *tail = e
    rust_x, lean_x, tag = term(x)
    if op in ("not", "bnot"):
        name = "Not" if op == "not" else "BNot"
        return (f"Term::{name}(Box::new({rust_x}))", f"(.unary .{'notP' if op=='not' else 'notB'} {lean_x})", tag)
    if op in ("decide", "toBool"):
        name = "decide" if op == "decide" else "Makoto.toBool"
        return (f'app1("{name}", {rust_x})', f'(.app (.const "{name}") [{lean_x}])' , "bool")
    rust_y, lean_y, _ = term(tail[0])
    return (f"infix(Op::{op.title()}, {rust_x}, {rust_y})",
            f"(.infixOp .{op} {lean_x} {lean_y})", "prop")


RUST = '''
pub fn observations() {
    use ukehi::term::{infix, app, app1, Bv};
    let ids = ["a","b","c","d"].map(Bv::new);
    for expr in CASES {
        let mut ctx = Lowering {
            width: 5, bound: BTreeMap::new(), locals: BTreeMap::new(),
            columns: BTreeMap::new(), length_facts: vec![], formulas: vec![],
            interned: HashMap::new(), terms: 0,
        };
        for (i, binder) in ids.iter().enumerate() {
            let mut row = vec![0;5];
            row[i+1] = 1;
            let id = ctx.insert(Formula::Nonnegative(row));
            ctx.locals.insert(binder.id, if i<2 {Value::Prop(id)} else {Value::Bool(id)});
        }
        let (tag,root) = match ctx.term(&expr,0) {
            Err(_) => { println!("reject"); continue; },
            Ok(Value::Prop(id)) => ("prop",id), Ok(Value::Bool(id)) => ("bool",id),
            _ => panic!("unexpected logical result"),
        };
        let mut nodes = vec![];
        for f in &ctx.formulas {
            let entry = match f {
                Formula::Nonnegative(r) => format!("(.atom {})",r.iter().position(|&v|v==1).unwrap()-1),
                Formula::Constant(b) => format!("(.literal {b})"),
                Formula::Not(i) => format!("(.neg {i})"),
                Formula::And(i,j) => format!("(.binary .conj {i} {j})"),
                Formula::Or(i,j) => format!("(.binary .disj {i} {j})"),
                Formula::Iff(i,j) => format!("(.binary .equiv {i} {j})"),
            };
            nodes.push(entry);
        }
        println!("{} {} [{}]",tag,root,nodes.join(", "));
    }
}
'''

LEAN = '''import audit.NativeProof.DirectFormulaRaw
open NativeProof NativeProof.DirectFormula NativeProof.StructuralIntern NativeProof.ScalarNodes

def initial : Arena Nat := ([0,1,2,3] : List Nat).foldl
  (fun s i => (StructuralIntern.insert s (.atom i)).1) (empty Nat)
def tags (i : Nat) : Option SortTag :=
  if i < 2 then some .prop else if i < 4 then some .bool else none

def observe (tag : SortTag) (raw : RawGround.Raw) : Option (Nat × List (Node Nat)) := do
  let e ← reify tags 128 tag raw
  let (out,root) ← lower (cached fun _ i => some i) e initial
  return (root,out.nodes)
'''


def compare(path, source, cases, library, dependency_dir):
    rust = path / "visitor.rs"
    rust.write_text("#![allow(dead_code,unused_imports)]\nmod visitor {\n" + source[:source.index("fn directions(")].replace("//!", "//")
                    + RUST.replace("CASES", "[" + ",\n".join(r for r, _, _ in cases) + "]") + "\n}\nfn main() { visitor::observations(); }\n")
    binary = path / "visitor"
    subprocess.run(["rustc", "--edition=2021", "-Dwarnings", rust, "--extern", "ukehi="+str(library),
                    "-L", "dependency="+str(dependency_dir), "-o", binary], check=True)
    rows = subprocess.check_output([binary], text=True).splitlines()
    if len(rows) != len(cases):
        raise ValueError("incomplete production observations")
    output = []
    for (_, e, expected_tag), row in zip(cases, rows):
        if row == "reject":
            if expected_tag not in ("reject:prop", "reject:bool"):
                raise ValueError(f"unexpected production refusal for {e}")
            tag = expected_tag.split(":")[1]
            output.append(f"example : observe .{tag} {e} = none := by decide")
            continue
        tag, idx, nodes = row.split(" ", 2)
        if tag != expected_tag:
            raise ValueError(f"unexpected source sort for {e}")
        output.append(f"example : observe .{tag} {e} = some ({int(idx)}, {nodes}) := by decide")
    return output


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--mutations", action="store_true")
    args = cli.parse_args()
    cargo = subprocess.check_output(["cargo", "build", "--offline", "--locked", "-p", "ukehi",
                                     "--message-format=json"], cwd=ROOT, text=True)
    libraries = {m["target"]["name"]:Path(p) for line in cargo.splitlines()
                 if (m:=json.loads(line))["reason"] == "compiler-artifact"
                 for p in m["filenames"] if p.endswith(".rlib")}
    cases = [term(e) for e in expressions()]
    cases.extend([
        ("Term::Not(Box::new(Term::BTrue))", "(.unary .notP (.bool true))", "reject:prop"),
        ("Term::BNot(Box::new(Term::True))", "(.unary .notB (.prop true))", "reject:bool"),
        ("infix(Op::Or, Term::BTrue, Term::True)", "(.infixOp .or (.bool true) (.prop true))", "reject:prop"),
        ('app1("decide", Term::BFalse)', '(.app (.const "decide") [.bool false])', "reject:bool"),
        ('app(Term::Const("decide"), vec![Term::True, Term::False])',
         '(.app (.const "decide") [.prop true, .prop false])', "reject:bool"),
        ('Bv::new("unbound").var()', "(.var 4)", "reject:prop"),
    ])
    source = LOWER.read_text()
    with tempfile.TemporaryDirectory(prefix="makoto-direct-formula-") as folder:
        path = Path(folder)
        def run(text):
            return compare(path, text, cases, libraries["ukehi"], libraries["makoto_base"].parent)
        baseline = run(source)
        proof = path / "DirectFormulaCases.lean"
        proof.write_text(LEAN + "\n".join(baseline) + "\n")
        subprocess.run(["lean", "-DwarningAsError=true", proof],cwd=FORMAL,check=True)
        accepted = sum(not tag.startswith("reject:") for _, _, tag in cases)
        print(f"Matched {accepted} logical terms, result tags, root IDs and complete Rust graphs, "
              f"plus {len(cases) - accepted} malformed-term refusals.")
        if args.mutations:
            for label, old, new in MUTATIONS:
                if source.count(old) != 1:
                    raise ValueError(f"expected unique mutation site for {label}")
                observed = run(source.replace(old, new))
                changed = sum(a != b for a, b in zip(observed, baseline))
                if not changed:
                    raise ValueError(f"unobserved change to {label}")
                print(f"Rejected {label}: {changed} graph observations changed.")


if __name__ == "__main__":
    main()
