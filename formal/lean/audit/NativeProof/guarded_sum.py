"""Read the accepted guarded-sum equation and the corresponding native update rule."""

import argparse
import hashlib
import re
import os
import subprocess
import tempfile
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
OUTPUT = HERE / "GuardedSumSource.lean"
SOURCE_DIGEST = "f0f5eada3fb122258eed2c5a6c38fbd8addfa044363cc1347282389c08d306f8"
RULE_DIGEST = "bc3d13f54046fd8ff52f85b2de386f9ddaf0482c00fc0b4922e0fd59cd0ed265"


def extract(source):
    decl, rule = source.split("\n// ---- sum normalizer ----\n")
    decl = decl[decl.index("fn emitted_body("):]
    rule = rule[rule.index("fn word("):]
    sites = [
        (r"default\.as_ref\(\) == &int\((-?\d+)\)", "0"),
        (r"empty_value\.as_ref\(\) == &int\((-?\d+)\)", "0"),
        (r"let last = infix\(Op::Sub, len\.clone\(\), int\((\d+)\)\);", "1"),
        (r"step\.as_ref\(\) == &infix\(Op::(Add|Sub),", "Add"),
        (r"let value = infix\(Op::Add, infix\(Op::(Sub|Add), old, cell\)", "Sub"),
    ]
    # Normalize only the fields reflected in the model. Any new acceptance
    # path, guard, operand or recursion pattern requires a separate review.
    values = []
    for i, (pattern, expected) in enumerate(sites):
        current = decl if i < 4 else rule
        hits = list(re.finditer(pattern, current))
        if len(hits) != 1:
            raise ValueError(f"unrecognized sum matcher at {pattern}")
        match = hits[0]
        values.append(match[1])
        start, end = match.span(1)
        normalized = current[:start] + expected + current[end:]
        if i < 4:
            decl = normalized
        else:
            rule = normalized
    for text, digest in [(decl, SOURCE_DIGEST), (rule, RULE_DIGEST)]:
        if hashlib.sha256(text.encode()).hexdigest() != digest:
            raise ValueError("unrecognized guarded sum rule; inspect the changed source")
    default, empty, offset, addition, change = values
    operators = {"Add": "+", "Sub": "-"}
    return f"""-- Generated from Ukehi's guarded sum recognizer and Kamotsu's sum-update rule.
import Makoto.Proof.Seq
namespace NativeProof.GuardedSum
open Makoto.Seq

def Word (x : Int) := 0 ≤ x ∧ x ≤ 18446744073709551615
def Domain (s : List Int) := ∀ i, 0 ≤ i → i < len s → Word (get s i)

noncomputable def body (f : List Int → Int) (s : List Int) : Int := by
  classical
  exact if Domain s then
    if len s = 0 then {empty}
    else f (subrange s 0 (len s - {offset})) {operators[addition]} get s (len s - {offset})
    else {default}

def updateValue (f : List Int → Int) (s : List Int) (i v : Int) :=
  f s {operators[change]} get s i + v
end NativeProof.GuardedSum
"""


def check_emitted():
    # The Ukehi conformance and guarded-sum integration tests require the
    # bytes in this fixture to equal the actual regenerated Defs module.
    source = (ROOT / "crates/ukehi/tests/golden/ledger_sum/Defs.lean").read_text()
    theorem = """
open NativeProof.GuardedSum
theorem ledgerEquation : Equation MakotoPkg.m_ledger.sf_sum := by
  intro s
  rw [MakotoPkg.m_ledger.sf_sum]
  classical
  by_cases eligible : Domain s
  · have tests := eligible
    unfold Domain Word at tests
    rw [dif_pos tests, body, if_pos eligible]
    by_cases empty : Makoto.Seq.len s = 0 <;> simp_all
  · have tests := eligible
    unfold Domain Word at tests
    rw [dif_neg tests, body, if_neg eligible]

theorem ledgerUpdate (s : List Int) (i v : Int)
    (hs : Domain s) (hv : Word v) (lo : 0 ≤ i) (hi : i < Makoto.Seq.len s) :
    MakotoPkg.m_ledger.sf_sum (Makoto.Seq.update s i v) =
      MakotoPkg.m_ledger.sf_sum s - Makoto.Seq.get s i + v :=
  normalized_update _ ledgerEquation s i v hs hv lo hi
"""
    formal = HERE.parents[1]
    with tempfile.TemporaryDirectory(prefix="makoto-guarded-sum-") as tmp:
        file = Path(tmp) / "LedgerSum.lean"
        file.write_text("import audit.NativeProof.GuardedSum\n" + source + theorem)
        base = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=formal, text=True).strip()
        tool = Path(subprocess.check_output(["lake", "env", "which", "lean"], cwd=formal, text=True).strip())
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([tmp, base])}
        subprocess.run([tool, "-DwarningAsError=true", "-Dlinter.unusedVariables=false",
                        "-o", "LedgerSum.olean", file], cwd=tmp, env=env, check=True)
        subprocess.run([tool.with_name("leanchecker"), "LedgerSum"], cwd=tmp, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--declaration", action="store_true")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    src = "\n// ---- sum normalizer ----\n".join((ROOT / p).read_text().split("\n#[cfg(test)]", 1)[0] for p in (
        "crates/ukehi/src/sum.rs", "crates/kamotsu/src/native_proof/sums.rs"))
    result = extract(src)
    if args.write:
        OUTPUT.write_text(result)
    elif result != OUTPUT.read_text():
        raise ValueError("guarded sum source differs; regenerate and review")
    if args.declaration:
        check_emitted()
    if args.mutations:
        cases = [
            ("default.as_ref() == &int(0)", "default.as_ref() == &int(1)"),
            ("empty_value.as_ref() == &int(0)", "empty_value.as_ref() == &int(1)"),
            ("let last = infix(Op::Sub, len.clone(), int(1));", "let last = infix(Op::Sub, len.clone(), int(2));"),
            ("step.as_ref() == &infix(Op::Add,", "step.as_ref() == &infix(Op::Sub,"),
            ("let value = infix(Op::Add, infix(Op::Sub, old, cell)", "let value = infix(Op::Add, infix(Op::Add, old, cell)"),
        ]
        check_mutations(src, extract, OUTPUT.name, ["GuardedSumSource", "GuardedSum"],
                        [(a, b, "GuardedSum") for a, b in cases])


if __name__ == "__main__":
    main()
