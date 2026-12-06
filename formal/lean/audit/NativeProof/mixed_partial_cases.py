"""Compare stateful compound premise exits against Lowering::hypothesis."""
from pathlib import Path
import tempfile

from mixed_compare_cases import check_cases, compile_visitor


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
RUNS = [[0], [1], [2], [3], [4], [5], [6], [1, 0, 0], [0, 2, 1], [6, 0]]

RUST = """
pub fn run() {
    use ukehi::term::{and, infix, int, Bv};
    let [x,xs,p,local,unknown] = ["x","xs","p","local","unknown"].map(Bv::new);
    let list = Carrier::List(Box::new(Carrier::Int));
    let bind = |t: Carrier, body| Term::Let(local.clone(),t,Box::new(xs.var()),Box::new(body));
    for cases in RUNS {
        let mut ctx = Lowering {
            width: 4, bound: BTreeMap::from([(x.id,(2,Sort::Int)),(xs.id,(0,Sort::List(&Carrier::Int))),
                                            (p.id,(1,Sort::Prop))]),
            locals: BTreeMap::new(), columns: BTreeMap::new(), length_facts: vec![],
            formulas: vec![], interned: HashMap::new(), terms: 0,
        };
        let mut snapshots = vec![];
        for k in cases {
            let lhs = if k == 6 { Term::False } else { infix(Op::Ge,x.var(),int(0)) };
            let rhs = match k {
                0 => bind(list.clone(),p.var()),
                1 | 6 => bind(list.clone(),Term::Const("unrecognized")),
                2 => bind(list.clone(),local.var()),
                3 => bind(list.clone(),unknown.var()),
                4 => bind(Carrier::Int,p.var()),
                5 => bind(list.clone(),Term::Let(local.clone(),Carrier::Prop,Box::new(p.var()),Box::new(local.var()))),
                _ => unreachable!(),
            };
            let status = match ctx.hypothesis(&and(lhs,rhs)) {
                Ok(id) => id as i64,
                Err(LowerError::Unsupported(_)) => -1,
                Err(LowerError::InvalidOrLimit(_)) => -2,
            };
            assert!(ctx.locals.is_empty());
            let mut columns = ctx.columns.iter().map(|(p,(c,_))| (*c,*p)).collect::<Vec<_>>();
            columns.sort_unstable();
            let used = columns.iter().map(|(_,p)|*p).collect::<Vec<_>>();
            let cache = (0..3).map(|j| match ctx.columns.get(&j).map(|(_,v)|v) {
                None => "none".to_string(),
                Some(Value::Int(r)) => format!("some (.int {r:?})"),
                Some(Value::Prop(i)) => format!("some (.prop {i})"),
                Some(Value::Bool(i)) => format!("some (.bool {i})"),
                Some(Value::Sequence {element: Carrier::Int, length}) => format!("some (.list 0 {length:?})"),
                _ => panic!("unknown element"),
            }).collect::<Vec<_>>();
            let nodes = ctx.formulas.iter().map(|n| match n {
                Formula::Nonnegative(r) => format!(".atom {r:?}"),
                Formula::Constant(b) => format!(".literal {b}"),
                Formula::And(i,j) => format!(".binary .conj {i} {j}"),
                _ => panic!("unexpected gate"),
            }).collect::<Vec<_>>();
            snapshots.push(format!("({status},{used:?},[{}],{:?},[{}])",
                cache.join(","),ctx.length_facts,nodes.join(",")));
            if status == -2 { break }
        }
        println!("[{}]",snapshots.join(","));
    }
}
"""

LEAN = """import audit.NativeProof.MixedPartial
open NativeProof NativeProof.MixedPartial NativeProof.BinderRead
def decls : MixedInteger.Decls
  | 0 => some (2,.int) | 1 => some (0,.list 0) | 2 => some (1,.prop) | _ => none

def sample (k : Nat) : Conjunction :=
  let left := if k = 6 then .literal .prop false else .input (.comparison .ge (.var 0) (.lit 0))
  let bind := DirectLet.Expr.letE 3 (.list 0) (.var 1)
  let right : DirectLet.Expr := match k with
    | 0 => bind (.var 2) | 1 | 6 => bind .unsupported
    | 2 => bind (.var 3) | 3 => bind (.var 4)
    | 4 => .letE 3 .int (.var 1) (.var 2)
    | _ => bind (.letE 3 .prop (.var 2) (.var 3))
  ⟨left,right⟩

abbrev Snapshot := Int × List Nat × List (Option Val) × List Nat × List (ScalarNodes.Node (List Int))

def observe : List Nat → State → Option (List Snapshot)
  | [], _ => some []
  | k::ks, s => do
    let (out,st) ← visit decls 64 (sample k) s
    let code : Int := match st with | .accepted i => i | .unsupported => -1 | .failed => -2
    let here := (code,out.used,(List.range 3).map out.cache,out.lengths,out.arena.nodes)
    if st = .failed then return [here] else return here :: (← observe ks out)

set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
"""


def main():
    with tempfile.TemporaryDirectory(prefix="makoto-mixed-premises-") as name:
        area = Path(name)
        runs = "[" + ",".join(f"vec!{ks}" for ks in RUNS) + "]"
        observed = compile_visitor(ROOT, area, RUST.replace("RUNS", runs))
        if len(observed) != len(RUNS):
            raise ValueError("missing production traces")
        checks = [f"example : observe {ks} (BinderTrace.initial 3 64) = some {actual} := by decide +kernel"
                  for ks, actual in zip(RUNS, observed)]
        check_cases(HERE.parents[1], area, "MixedPartialObserved", LEAN + "\n".join(checks) + "\n")
        print(f"Matched {len(RUNS)} compound hypothesis runs on errors, roots, graphs, ordered slots, cached values and length facts.")


if __name__ == "__main__":
    main()
