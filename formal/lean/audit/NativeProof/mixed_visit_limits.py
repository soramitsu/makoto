"""Compare production's visit order, cumulative counter, and both resource guards with Lean."""
import itertools
import json
import re
from pathlib import Path
import subprocess
import tempfile

from mixed_compare_cases import run_ukehi_observer


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FORMAL = HERE.parents[1]
LOWER = ROOT / "crates/kamotsu/src/native_proof/lower.rs"

LEAN = """import audit.NativeProof.MixedVisitLimits
open NativeProof.RawGround NativeProof.MixedVisitLimits
def chain : Nat → Raw | 0 => .prop true | n+1 => .unary .notP (chain n)
def mixed : Raw × List Raw :=
  let number := Raw.letE 1 .integer (.unary .neg (.int 5)) (.infixOp .add (.var 1) (.int 1))
  let lhs := Raw.letE 0 .proposition (.infixOp .ge number (.int 0))
    (.infixOp .and (.var 0) (.unary .notP (.prop false)))
  let toBool := fun a => Raw.app (.const "Makoto.toBool") [a]
  let b := Raw.infixOp .eq (.unary .notB (toBool (.prop false))) (toBool (.unary .notP (.prop true)))
  let z := Raw.infixOp .eq (.int (-7)) (.unary .neg (.unary .neg (.int (-7))))
  (lhs,[b,z,.infixOp .and (.prop false) (chain 2)])
def countGoal (n : Nat) : Raw × List Raw := (.prop true,List.replicate 63 (chain 63) ++ [chain n])
def observed (args : Raw × List Raw) : Bool × List Nat :=
  (eligible args.1 args.2,attempted 0 (trace args.1 args.2))
"""
GOALS = ["mixed", *[f"(chain {n},[])" for n in [127, 128, 129]],
         "(.prop true,[.infixOp .and (chain 128) (chain 2)])", *[f"(countGoal {n})" for n in [61, 62, 63]]]


def lean_depths(depths):
    # Compress adjacent identical root traces so threshold fixtures stay small.
    roots = []
    for depth in depths:
        if depth == 0:
            roots.append([])
        roots[-1].append(depth)
    return "(" + " ++ ".join(f"(List.replicate {sum(1 for _ in repetitions)} {key}).flatten"
                              for key, repetitions in itertools.groupby(roots)) + ")"


def check_source(source):
    """Bind the traced mixed constructors to all their production visit sites."""
    def section(start, end):
        return source.split(start, 1)[1].split(end, 1)[0]

    limits = dict(re.findall(r"const (MAX_TERMS|MAX_DEPTH): usize = (\d+);", source))
    guard = " ".join(section("fn visit(&mut self, depth: usize) -> Result<()> {", "fn hypothesis(").split())
    if limits != {"MAX_TERMS": "4096", "MAX_DEPTH": "128"} or guard != (
        'self.terms += 1; if self.terms > MAX_TERMS || depth > MAX_DEPTH { '
        'return Err("native proof limit: term count or depth".into()); } Ok(()) }'
    ):
        raise ValueError("review the term visitation guard")

    def calls(body):
        return [" ".join(x.split()) for x in re.findall(r"self\.(?:term|visit)\([^)]*\)", body)]

    hyps = section("fn hypothesis(", "fn term(")
    if "if let Term::Infix(Op::Eq, left, right) = t {" not in hyps or calls(hyps) != [
        "self.visit(0)", "self.term(left, 1)", "self.term(right, 1)", "self.term(t, 0)"
    ]:
        raise ValueError("review the top-level equality premise visits")
    scalar = section("fn term(", '"Makoto.Seq.len"')
    if "let child = depth + 1;" not in scalar or calls(scalar) != [
        "self.visit(depth)", "self.term(a, child)", "self.term(a, child)", "self.term(a, child)",
        "self.term(left, child)", "self.term(right, child)", "self.term(&args[0], child)"
    ]:
        raise ValueError("review mixed leaf, unary, infix or builtin child visits")
    scoped = section("Term::Let(binder, carrier, value, body) => {", "Term::Forall(")
    if calls(scoped) != ["self.term(value, child)", "self.term(body, child)"]:
        raise ValueError("review eager scoped initialization and body visits")
    goal = section("fn translate(goal: &Goal", "pending.reverse();")
    if "terms: 0," not in goal or not (
        goal.index("ctx.term(&goal.claim, 0)") < goal.index("for hyp in &goal.hyps")
        < goal.index("ctx.hypothesis(&hyp.term)")
    ):
        raise ValueError("review claim and hypothesis visit order")


def main():
    src = LOWER.read_text()
    check_source(src)
    mark = "        self.terms += 1;"
    if src.count(mark) != 1:
        raise ValueError("review the production visit instrumentation")
    lower = src[:src.index("\n#[cfg(test)]\nmod tests {")].replace("//!", "//")
    lower = lower.replace(mark, mark + "\n        super::VISITS.with_borrow_mut(|v| v.push((self.terms,depth)));")
    prefix = json.dumps(str(LOWER.with_name("lower_prefix.rs")))
    rust = ("#![allow(unused_imports,dead_code)]\nmod lower {\n" + lower + "\n}\n" +
            f"#[path={prefix}] mod lower_prefix;\n" + HERE.joinpath("mixed_visit_limits.rs").read_text())
    with tempfile.TemporaryDirectory(prefix="makoto-visit-limits-") as folder:
        tmp = Path(folder)
        records = [json.loads(line) for line in run_ukehi_observer(ROOT,tmp,rust)]
        if len(records) != len(GOALS):
            raise ValueError("missing production observations")
        checks = []
        for goal, (ok, depths) in zip(GOALS,records):
            checks.extend([f"  unless observed {goal} == ({str(ok).lower()},{lean_depths(depths)}) do",
                           f'    throw (IO.userError "visit trace or verdict disagrees for {goal}")'])
        driver = tmp / "VisitLimitCases.lean"
        driver.write_text(LEAN + "\ndef main : IO Unit := do\n" + "\n".join(checks) + "\n")
        subprocess.run(["lean","--root",tmp,"-DwarningAsError=true","--run",driver],cwd=FORMAL,check=True)
        print("Matched every attempted depth and the shared counter in all eight complete Rust goal runs. "
              "4096 visits and depth 128 passed. Visit 4097 and depth 129 refused.")


if __name__ == "__main__":
    main()
