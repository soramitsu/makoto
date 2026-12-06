"""Compare the mixed scalar visitor with Rust on scoped, typed Ukehi terms."""
from dataclasses import dataclass
from pathlib import Path
import subprocess
import tempfile

from mixed_compare_cases import compile_visitor

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1]
ROOT = FORMAL.parents[1]


@dataclass(frozen=True)
class Expression:
    rust: str
    lean: str
    tag: str


def integer(z):
    return Expression(f"int({z}i128)", f"(.lit ({z}))", "int")


def var(idx, tag="int"):
    expr = f"(.var {idx})" if tag == "int" else f"(.localVar .{tag} {idx})"
    return Expression(f"vars[{idx}].var()", expr, tag)


def global_var(idx, tag):
    return Expression(f"vars[{idx}].var()", f"(.input (.global .{tag} {idx}))", tag)


def literal(b, tag):
    ctor = ("B" if tag == "bool" else "") + str(b)
    return Expression("Term::"+ctor, f"(.literal .{tag} {str(b).lower()})", tag)


def op(k, a, b):
    rust = f"infix(Op::{k.title()}, {a.rust}, {b.rust})"
    if k in ("add","sub","mul"):
        return Expression(rust, f"(.bin .{k} {a.lean} {b.lean})", "int")
    if a.tag == "int":
        return Expression(rust, f"(.input (.comparison .{k} {a.lean} {b.lean}))", "prop")
    operator = {"and":"conj", "or":"disj"}.get(k,k)
    return Expression(rust, f"(.binary .{operator} {a.lean} {b.lean})", "prop")


def neg(a):
    ctor = {"int":"Neg", "prop":"Not", "bool":"BNot"}[a.tag]
    return Expression(f"Term::{ctor}(Box::new({a.rust}))", f"(.neg {a.lean})", a.tag)


def decide(a, name="decide"):
    ctor = "decideBool" if name == "decide" else "toBool"
    return Expression(f'app1("{name}", {a.rust})', f"(.{ctor} {a.lean})", "bool")


def bind(i, rhs, body):
    rust = (f"Term::Let(vars[{i}].clone(), Carrier::{rhs.tag.title()}, "
            f"Box::new({rhs.rust}), Box::new({body.rust}))")
    return Expression(rust, f"(.bind {i} {rhs.lean} {body.lean})", body.tag)


def corpus():
    a,b = var(0),var(1)
    x = op("sub", b, integer(3))
    y = op("add", a, integer(-5))
    cmp = op("le", x, y)
    local = bind(3, op("sub", b, a), op("add", neg(var(3)), var(3)))
    nested = bind(3, op("sub", x, y),
                  bind(4, op("mul", var(3), integer(-2)), op("add", var(4), var(3))))
    kept = bind(2, cmp, bind(3, decide(var(2,"prop")), op("ne", var(3,"bool"), decide(cmp))))
    terms = [cmp, op("lt", a, a), op("gt", integer(-(2**31)), integer(2**31-1)),
             op("eq", local, integer(0)), op("ge", nested, local), kept,
             neg(kept), decide(neg(kept),"Makoto.toBool"),
             bind(2, cmp, bind(3, var(2,"prop"), op("imp",var(3,"prop"), var(2,"prop")))),
             bind(2, decide(cmp), op("eq",neg(var(2,"bool")), decide(neg(cmp)))),
             op("and", bind(2,cmp,var(2,"prop")),bind(2,literal(False,"prop"),var(2,"prop"))),
             op("or", op("lt",bind(2,b,var(2)),a),op("gt",bind(2,a,var(2)),b)),
             op("and",neg(cmp),op("ge",integer(-1),local)),
             op("eq", literal(True,"bool"), decide(cmp))]
    for relation in ("lt","le","gt","ge","eq","ne"):
        for left,right in ((x,y),(neg(nested),op("mul",integer(3),a)),(local,local)):
            terms.append(op(relation,left,right))
    flag, prop = global_var(6, "bool"), global_var(7, "prop")
    terms.extend([flag, prop, op("eq", flag, decide(cmp)), op("eq", decide(prop,"Makoto.toBool"),flag),
                  op("and", prop, op("eq", flag, decide(prop))), op("ne", flag, flag),
                  bind(3, flag, op("eq", var(3,"bool"),flag)), op("imp", cmp, prop)])
    rejected = [
        op("and", global_var(6,"prop"), prop), op("eq", global_var(7,"bool"), flag),
        op("le", var(6), a), bind(6, literal(True,"prop"), var(6,"prop")),
        op("eq", op("mul",a,b),integer(2)),                        # Two nonconstant rows
        op("ge",op("add",integer(2**127-1),integer(1)),a),          # Coefficient overflow
        op("le",neg(integer(-(2**127))),b),                        # Signed negation overflow
        op("eq",bind(0,integer(1),var(0)),a),                      # Integer binder reuses global
        bind(0,cmp,var(0,"prop")),                                # Logical binder reuses global
        bind(2,cmp,bind(2,cmp,var(2,"prop"))),                     # Active logical binder
        bind(2,cmp,op("le",bind(2,b,var(2)),integer(1))),           # Integer let reuses logical binder
        bind(2,cmp,op("le",var(2),integer(0))),                    # Integer use of a proposition
        bind(2,cmp,neg(var(2,"bool"))),                            # Boolean use of a proposition
        bind(2,decide(cmp),neg(var(2,"prop"))),                    # Proposition use of a Boolean
        op("gt",bind(3,a,bind(3,b,var(3))),integer(1)),             # Active integer binder
        op("le",var(5),b),                                         # Unbound integer
        neg(var(5,"prop")),                                        # Unbound proposition
    ]
    return [(e, True) for e in terms] + [(e, False) for e in rejected]


RUST = '''
pub fn run() {
    use ukehi::term::{app1, infix, int, Bv};
    let vars = ["i32a", "i32b", "u", "v", "w", "unknown", "flag", "predicate"].map(Bv::new);
    for term in INPUTS {
        let mut ctx = Lowering {
            width: 5, bound: BTreeMap::from([(vars[0].id,(0,Sort::Int)),(vars[1].id,(1,Sort::Int)),
                (vars[6].id,(3,Sort::Bool)),(vars[7].id,(2,Sort::Prop))]),
            locals: BTreeMap::new(), columns: BTreeMap::new(), length_facts: vec![],
            formulas: vec![], interned: HashMap::new(), terms: 0,
        };
        let result = ctx.term(&term,0);
        assert!(ctx.locals.is_empty());
        match result {
            Err(_) => println!("none"),
            Ok(Value::Prop(root) | Value::Bool(root)) => {
                let tag = if matches!(result,Ok(Value::Bool(_))) {"bool"} else {"prop"};
                let nodes: Vec<_> = ctx.formulas.iter().map(|n| match n {
                    Formula::Nonnegative(row) => format!("(.atom {:?})",row),
                    Formula::Constant(b) => format!("(.literal {b})"),
                    Formula::Not(i) => format!("(.neg {i})"),
                    Formula::And(i,j) => format!("(.binary .conj {i} {j})"),
                    Formula::Or(i,j) => format!("(.binary .disj {i} {j})"),
                    Formula::Iff(i,j) => format!("(.binary .equiv {i} {j})"),
                }).collect();
                // Production emits each stored dense column in declaration order.
                let columns: Vec<_> = ctx.columns.iter().map(|(pos,(n,_))|format!("({pos},{n})")).collect();
                println!("{tag} {root} [{}] [{}]",columns.join(", "),nodes.join(", "));
            },
            _ => panic!("unexpected integer result"),
        }
    }
}
'''

LEAN = """import audit.NativeProof.MixedScalar
open NativeProof NativeProof.DirectFormula NativeProof.ScalarNodes
def decls : MixedInteger.Decls := fun i =>
  if i < 2 then some (i,.int) else if i = 6 then some (3,.bool) else if i = 7 then some (2,.prop) else none
def columns (s : BinderRead.State) : List (Nat × Nat) :=
  (s.used.zipIdx.map (fun (p,j) => (p,j+1))).mergeSort (fun a b => a.1 ≤ b.1)
def observe (t : MixedScalar.Term tag) : Option (Nat × List (Nat × Nat) × List (Node (List Int))) := do
  let (s,i) ← MixedScalar.run decls 64 t (BinderTrace.initial 4 64)
  return (i,columns s,s.arena.nodes)
"""


def main():
    entries=corpus()
    cases="["+",\n".join(expr.rust for expr,_ in entries)+"]"
    with tempfile.TemporaryDirectory(prefix="makoto-mixed-scalar-") as folder:
        tmp=Path(folder)
        observed=compile_visitor(ROOT,tmp,RUST.replace("INPUTS",cases))
        if len(observed)!=len(entries):
            raise ValueError("incomplete mixed scalar observations")
        tests=[]
        for (expr,accepted),result in zip(entries,observed):
            if (result != "none") != accepted:
                raise ValueError(f"Rust {result} for {expr.rust}")
            expected="none"
            if accepted:
                tag,root,tail=result.split(" ",2)
                if tag != expr.tag:
                    raise ValueError(f"unexpected result tag for {expr.rust}")
                col,nodes=tail.split("] [",1)
                expected=f"some ({int(root)}, {col}], [{nodes})"
            tests.append(f"  unless decide (observe {expr.lean} = {expected}) do\n"
                         f'    throw (IO.userError "mixed term {len(tests)+1} disagreed")')
        unit = tmp / "MixedScalarCases.lean"
        unit.write_text(LEAN + "\ndef main : IO Unit := do\n" + "\n".join(tests) + "\n")
        subprocess.run(["lean", "--root", tmp, "-DwarningAsError=true", "--run", unit], cwd=FORMAL, check=True)
        passed=sum(ok for _,ok in entries)
        print(f"Matched {passed} mixed terms on result sort, root ID, graph nodes and ordered columns, "
              f"plus {len(entries)-passed} refusal cases.")


if __name__=="__main__":
    main()
