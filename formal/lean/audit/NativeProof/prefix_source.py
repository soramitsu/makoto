"""Extract the lowerer's arithmetic recording and early-exit effects for the kernel audit."""
import argparse
import hashlib
import json
import os
import subprocess
import tempfile
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
LOWER = ROOT / "crates/kamotsu/src/native_proof/lower.rs"
DIFFERENCE = ROOT / "crates/kamotsu/src/native_proof/lower_prefix.rs"


def tokens(text):
    text = re.sub(r"//[^\n]*", "", text)
    return " ".join(re.findall(r'"(?:[^"\\]|\\.)*"|[a-zA-Z_0-9]+|::|=>|->|==|!=|<=|>=|\.\.|[^\s]', text))


def block(source, signature):
    start = source.index(signature)
    brace = source.index("{", start)
    depth = 0
    for i in range(brace, len(source)):
        depth += (source[i] == "{") - (source[i] == "}")
        if not depth:
            return tokens(source[start:i+1])
    raise ValueError(signature)


def one(text, expected, replacement):
    if text.count(expected) != 1:
        raise ValueError(f"expected exactly one audited source fragment: {expected}")
    return text.replace(expected, replacement)


def extraction(source, differences, verify=True):
    rows = block(source, "fn rows(&self, formulas:")
    template = tokens('''fn rows(&self, formulas: &[Formula]) -> Result<Branch> {
      self.rows.iter().copied().map(|(id,positive)| {
        let Formula::Nonnegative(row) = &formulas[id] else { return Err(TYPE.into()); };
        if CONDITION { Ok(row.clone()) } else {
          let mut neg=row.clone();
          neg[0] = CONSTANT - neg[0];
          for x in &mut neg[1..] { *x = x.checked_neg().ok_or(OVERFLOW)?; }
          Ok(neg)
        }
      }).collect()
    }''')
    match = re.search(r"neg \[ 0 \] = (?P<bias>- [0-9]+|[0-9]+) - neg \[ 0 \] ;", rows)
    if not match:
        raise ValueError("unrecognized integer complement")
    bias = int(match["bias"].replace(" ", ""))
    negated = tokens("if !positive {") in rows
    condition = tokens("!positive" if negated else "positive")
    if rows != template.replace("CONDITION", condition).replace("CONSTANT", match["bias"]):
        raise ValueError("unrecognized successful arithmetic row rendering")
    traversal = block(source, "fn expand_with_cuts(")
    # Bind the source of the atom polarity, the immutable row lookup and its
    # recording order. The same case is ultimately materialized by Case::rows.
    known = tokens('let positive = case.known[id].expect("queued assignment");')
    if tokens("if let Formula::Nonnegative(row) = &formulas[id] {") + " " + known not in traversal:
        raise ValueError("unmatched atom ID / polarity lookup")
    prefix = tokens("case.rows.push((id,positive));")
    flipped = tokens("case.rows.push((id,!positive));") in traversal
    traversal = one(traversal, tokens("case.rows.push((id,!positive));") if flipped else prefix, "RECORD")
    actions = []
    def stop(prefix, name):
        nonlocal traversal
        match = re.search(re.escape(tokens(prefix)) + r" (break ' propagate|continue ' cases) ;", traversal)
        if not match:
            raise ValueError(f"unrecognized {name} early exit")
        old = match[0]
        actions.append(match[1].startswith("break"))
        traversal = one(traversal, old, tokens(prefix) + " EXIT_" + name)
    stop(".is_some_and(|opposite| c <= -1 - opposite) {", "opposite")
    stop("let Some(gate) = case.splits.pop_front() else {", "finished")
    stop("if stop {", "selected")
    stop("if differences.conflicts(&case.rows,&mut prefix_work) {", "difference")
    end = tokens("branches.push(case.rows(formulas)?); } Ok(branches) }")
    if not traversal.endswith(end):
        raise ValueError("an emitted case must use its own arithmetic rows")
    if traversal.count(tokens("continue 'cases;")) != 1 or tokens("if !case.propagate(*gate,formulas) { continue 'cases; }") not in traversal:
        raise ValueError("only a failed logical propagation may discard a case")
    # The normalized hash fixes the remainder of the control program, including
    # all branches, constants, mutable aliases, the exact fork and its continuations.
    # Captured effects above are masked so negative controls reach the Lean theorems.
    fingerprint = hashlib.sha256(traversal.encode()).hexdigest()
    diff = block(differences, "pub(super) fn conflicts(")
    if not diff.startswith(tokens("pub(super) fn conflicts(&self,rows:&[(usize,bool)],budget:&mut usize)->bool {")):
        raise ValueError("the difference heuristic must have read-only access to the arithmetic prefix")
    if "unsafe" in tokens(differences).split():
        raise ValueError("difference oracle uses unchecked Rust")
    translate = tokens(source[source.index("let mut branches = expand_with_cuts(&ctx.formulas"):source.index("super::audit::dag(")])
    projection=tokens('''if branches.is_empty() { branches.push(vec![ctx.constant(-1)]); }
      let columns: Vec<_> = std::iter::once(0).chain(ctx.columns.values().map(|(c,_)| *c)).collect();
      for branch in &mut branches { for row in branch { *row=columns.iter().map(|&c|row[c]).collect(); } }''')
    if projection not in translate:
        raise ValueError("unrecognized empty sentinel or column projection")
    if verify and fingerprint != SCHEDULE:
        raise ValueError(f"Rust traversal changed; review control effects: {fingerprint}")
    return (negated,bias,flipped,actions,fingerprint)


REDUCER = "0eedfb2d6fb6b49918c8d4b4f249765a57ea8795b1d6db6f4651ba6a0afec15f"
SCHEDULE = "84df4ce614a6d356664228fd85fff087c57ba308e7ff8debbc1951cf7b24bde8"


def runtime(source, differences):
    formula = source[source.index("pub(super) enum Formula {"):source.index("\n}", source.index("pub(super) enum Formula {"))+2]
    start = source.index("if branches.is_empty()",source.index("let mut branches = expand_with_cuts(&ctx.formulas"))
    projection = source[start:source.index("#[cfg(test)]",start)]
    methods = source[source.index("pub(super) fn reduce_integer_row("):source.index("#[cfg(test)]\npub(super) fn lower(")]
    methods += "\nstruct Context { width: usize, columns: BTreeMap<usize,(usize,())> }\n"
    methods += "impl Context { " +block(source, "fn constant(&self, n: i128)")+" }\n"
    methods += "fn project(mut branches:Vec<Branch>,ctx:&Context)->Vec<Branch>{"+projection+"branches}\n"
    event_patterns = [
        r"(is_some_and[(][|]opposite[|] c <= -1 - opposite[)]\s*[{]\s*)",
        r"(let Some[(]gate[)] = case.splits.pop_front[(][)] else [{]\s*)",
        r"(if stop [{]\s*)",
        r"(if differences.conflicts[(]&case.rows, &mut prefix_work[)] [{]\s*)",
    ]
    for index, pattern in enumerate(event_patterns):
        methods, count = re.subn(pattern + r"(?=break 'propagate;|continue 'cases;)",
                                lambda m: m[0]+f"super::event({index});", methods)
        if count != 1:
            raise ValueError("ambiguous traversal instrumentation")
    with tempfile.TemporaryDirectory(prefix="makoto-prefix-source-") as tmp:
        folder=Path(tmp)
        (folder/"formula.rs").write_text(formula)
        (folder/"methods.rs").write_text(methods)
        (folder/"differences.rs").write_text("\n".join(line for line in differences.splitlines() if not line.startswith("//!")))
        env=dict(os.environ, PREFIX_FORMULA=str(folder/"formula.rs"), PREFIX_METHODS=str(folder/"methods.rs"),
                 PREFIX_DIFFERENCE=str(folder/"differences.rs"))
        binary=folder/"prefix"
        subprocess.run(["rustc","--edition=2024","-Dwarnings",HERE/"prefix_runtime.rs","-o",binary],env=env,check=True)
        cases=[json.loads(line) for line in subprocess.check_output([binary],text=True).splitlines()]
        if len(cases)!=9:
            raise ValueError("unexpected runtime prefix trace count")
        return cases


def lean(name, result):
    flip, bias, mark, stops, _ = result
    truth=lambda b: str(b).lower()
    return (f"def {name} : Effects := ⟨{truth(flip)}, {bias}, {truth(mark)}, "
            + ", ".join(map(truth,stops))+"⟩\n")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    args=parser.parse_args()
    source=LOWER.read_text(); differences=DIFFERENCE.read_text()
    live=extraction(source,differences)
    out="-- Generated by prefix_source.py from lower.rs and lower_prefix.rs.\nnamespace NativeProof.Prefix\n\n"
    out+="structure Effects where\n  flipRow : Bool\n  negBias : Int\n  flipMark : Bool\n  opposite : Bool\n  finished : Bool\n  selected : Bool\n  difference : Bool\n\n"
    out+=lean("actual",live)
    mutations=[("offByTwo","neg[0] = -1 - neg[0]","neg[0] = -2 - neg[0]"),
               ("reversedMark","case.rows.push((id, positive))","case.rows.push((id, !positive))"),
               ("droppedCut","if stop {\n                    break 'propagate;","if stop {\n                    continue 'cases;")]
    for name,old,new in mutations:
        out+=lean(name,extraction(one(source,old,new),differences))
    # The Euclidean loop and every successful reducer operation are bound to
    # the arbitrary-width theorems. Unexpected arithmetic requires review.
    reducer = block(source,"pub(super) fn reduce_integer_row(")
    normalized = one(reducer, tokens("row[0] = row[0].div_euclid(positive);"), "FLOOR")
    if hashlib.sha256(normalized.encode()).hexdigest() != REDUCER:
        raise ValueError("unrecognized gcd reducer: "+hashlib.sha256(normalized.encode()).hexdigest())
    outputs=runtime(source,differences)
    for name,rows in zip(["oppositeRows","finishedRows","selectedRows","differenceRows","emptyCutRows"],outputs):
        out+=f"def {name} : List (List (List Int)) := {json.dumps(rows)}\n"
    out+=f"def gcdRows : List (List Int) := {json.dumps(outputs[5])}\n"
    for name,rows in zip(["projectedRows","sentinelRows"],outputs[6:]):
        out+=f"def {name} : List (List (List Int)) := {json.dumps(rows)}\n"
    wrongFloor=one(source,"row[0] = row[0].div_euclid(positive);","row[0] /= positive;")
    out+=f"def truncatedGcd : List Int := {json.dumps(runtime(wrongFloor,differences)[5][0])}\n"
    early=one(differences,"if round == largest {","if round == 0 {")
    false_positive=runtime(source,early)[8]
    if len(outputs[8]) < 2 or len(false_positive) != 1:
        raise ValueError("difference control must stop the feasible case before forking")
    out+=f"def prematureCycle : List (List (List Int)) := {json.dumps(false_positive)}\n"
    dropped=one(source,mutations[-1][1],mutations[-1][2])
    out+=f"def droppedRows : List (List (List Int)) := {json.dumps(runtime(dropped,differences)[2])}\n"
    out+="\nend NativeProof.Prefix\n"
    path=HERE/"PrefixSource.lean"
    if args.write: path.write_text(out)
    elif path.read_text()!=out: raise SystemExit("recorded Rust prefix effects changed")
    print("Matched Rust arithmetic row rendering, four prefix exits, scheduling, gcd/projection cases and five altered controls.")


if __name__=="__main__":
    main()
