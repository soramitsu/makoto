#!/usr/bin/env python3
"""Independently prove the actual Ukehi proposition using a packaged native witness."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from fixture_cli import rehearsal_flags

sys.dont_write_bytecode = True
import core_witness

FORMAL = Path(__file__).resolve().parents[2]
ROOT = FORMAL.parent.parent
GOAL = "balance::lower#d.lemma.1"


def run(argv, cwd, *, ok=True):
    p = subprocess.run(argv, cwd=cwd, capture_output=True, text=True)
    if (p.returncode == 0) != ok:
        raise RuntimeError(f"{argv} returned {p.returncode}\n{p.stdout}\n{p.stderr}")
    return p.stdout + p.stderr


def package(where, coefficient, conclusion):
    source = where / "src"
    source.mkdir(parents=True)
    (where / "Kamotsu.toml").write_text(
        '[package]\nname="witness"\nversion="0.1.0"\nedition="2027"\n'
        '[toolchain]\nmakoto="0.1.0"\n[library]\nmodules=["balance"]\n'
    )
    (source / "balance.mkt").write_text("fn noop() {}\n")
    (source / "balance.proof.mkt").write_text(
        "pub lemma lower(x: int, y: int)\n"
        f"    requires {coefficient} * x + y >= 0\n    requires x - y >= 0\n"
        f"    ensures {conclusion}\n{{}}\n"
    )


def audit(cli, runner, where, coefficient):
    good, bad = where / "good", where / "bad"
    package(good, coefficient, "x >= 0")
    package(bad, coefficient, "x > 0")
    run([cli, "build", "--release", *rehearsal_flags(cli), "--native-proofs"], good)
    result = good / "target/release"
    run([cli, "verify", *rehearsal_flags(cli), result / "witness.ofuda", result / "witness"], good)
    cert = json.loads((result / "witness.ofuda").read_text())
    obligation, = cert["obligations"]
    evidence = json.loads((result / "witness.evidence" / obligation["evidence"].removeprefix("sha256:")).read_bytes())
    profile = cert["toolchain"]["saniwa_profile"]
    if not (obligation["id"] == evidence["id"] == GOAL and profile in ("makoto-linear/1", "makoto-linear/2", "makoto-linear/3")
            and evidence["profile"] == profile
            and evidence["translation"] == "direct" and obligation["goal"] == evidence["goal"]):
        raise ValueError("expected one direct Makoto proof for the source lemma")
    weights, = evidence["weights"]
    if len(weights) != 3 or any(type(w) is not int or not 0 <= w < 2**63 for w in weights):
        raise ValueError("expected one three-weight witness")

    # Use the proposition regenerated from the actual package. Lean's type
    # checker verifies that these three concrete rows follow from this goal.
    text = run([cli, "explain", GOAL], good)
    pattern = r"generated goal MakotoPkg\.Goals\.G1 \(digest " + re.escape(evidence["goal"]) + r"\):\n(.*?)\n  status:"
    match = re.search(pattern, text, re.S)
    if not match:
        raise ValueError("missing regenerated goal matching the native certificate")
    statement = "\n".join(line.removeprefix("    ") for line in match[1].splitlines())
    witness = "[" + ", ".join(map(str, weights)) + "]"
    program = json.loads(core_witness.core_bytes(runner))["fns"]
    declaration, ids = core_witness.declaration(program)
    rows = [[-1, -1, 0], [0, coefficient, 1], [0, 1, -1]]
    call, _ = core_witness.matrix(rows, weights)
    observed = json.loads(subprocess.check_output(
        [runner], input=json.dumps(call)+"\n", text=True
    ))
    if observed["ok"] is not True:
        raise ValueError("embedded interpreter rejected the source counterexample matrix")
    observed_call = core_witness.matrix_observation(call, ids)
    helpers = (core_witness.comparison_proof(ids["greater"]) + core_witness.addition_proof(ids["add_at"])
               + core_witness.product_proof(ids["add_product"], ids["add_at"]) + core_witness.matrix_template(ids))
    data = core_witness.seq(map(str, call["cells"]))
    selected = core_witness.seq(map(str, call["weights"]))
    concrete_input = f"""
private def actualInput : MatrixWire.Input := {{
  data := {data}
  weights := {selected}
  cols := 3
  rowsPositive := by decide
  colsPositive := by decide
  fits := by decide
  shape := by decide
  dataWords := by intro n h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  weightWords := by intro n h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
}}
"""
    (where / "Concrete.lean").write_text(
        """import audit.NativeProof.Axioms
import audit.NativeProof.MatrixDriver
import audit.NativeProof.CoreExec
open NativeProof NativeProof.Limbs NativeProof.CoreExec
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
""" + declaration + "\n" + helpers + concrete_input + statement + """
private def row (c a b : Int) : Row
  | 0 => c
  | 1 => a
  | 2 => b
  | _ => 0
private def rows := [row (-1) (-1) 0, row 0 """ + str(coefficient) + """ 1, row 0 1 (-1)]

private def observed := """ + observed_call + """
private theorem accepted : observed = some (.flag true, none) := by decide +kernel
private theorem agreement : observed = some (.flag (limbCertifies rows """ + witness + """ 2), none) :=
  by decide +kernel

theorem fromActualWitness : G1 := by
  intro x y h1 h2
  by_cases lower : 0 ≤ x
  · exact lower
  · apply False.elim
    apply certifies_sound rows """ + witness + """ [x, y]
    · apply limbCertifies_sound
      change limbCertifies rows _ 2 = true
      have h := agreement
      rw [accepted] at h
      simpa using h.symm
    intro r hr
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [value, dot, row] <;> omega

example : limbCertifies rows [0, 0, 0] 2 = false := by decide
example : ¬(∀ x y : Int, """ + str(coefficient) + """*x+y ≥ 0 → x-y ≥ 0 → x > 0) := by
  intro h
  have z := h 0 0 (by decide) (by decide)
  omega

/-- This proof uses the universal verified semantics of the extracted matrix
entry point directly on the live source goal and its actual packaged weights. -/
theorem fromActualDriver : G1 := by
  intro x y h1 h2
  by_cases lower : 0 ≤ x
  · exact lower
  · apply False.elim
    apply matrixArithmetic actualInput [x,y] (by rfl) """ + str(core_witness.MATRIX_PATH_FUEL) + """ accepted
    intro r member
    change r ∈ [_,_,_] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · change 0 ≤ -1 + ((-1)*x + (0*y + 0))
      omega
    · change 0 ≤ 0 + (""" + str(coefficient) + """ * x + (1*y + 0))
      omega
    · change 0 ≤ 0 + (1*x + ((-1)*y + 0))
      omega

private def signedInput : List (List HostMatrixSource.Coeff) :=
  [[-1,-1,0],[0,""" + str(coefficient) + """,1],[0,1,-1]]
private def multiplierInput : List HostMatrixSource.Weight := """ + witness + """
private theorem hostAccepted : RuntimeVerdict.defaultCheck actualTyped """ + str(ids["contradiction"]) + """ signedInput multiplierInput = some true :=
  by decide +kernel

theorem fromCheckedInvocation : G1 := by
  intro x y h1 h2
  by_cases lower : 0 ≤ x
  · exact lower
  · apply False.elim
    apply defaultInvocation signedInput multiplierInput [x,y] _ hostAccepted
    · intro r member
      simp only [signedInput, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · change 0 ≤ -1 + ((-1)*x + (0*y + 0))
        omega
      · change 0 ≤ 0 + (""" + str(coefficient) + """*x + (1*y + 0))
        omega
      · change 0 ≤ 0 + (1*x + ((-1)*y + 0))
        omega
    · intro r member
      simp only [signedInput, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> rfl

run_cmd checkNativeProofAxioms `fromCheckedInvocation
run_cmd checkNativeProofAxioms `fromActualWitness
run_cmd checkNativeProofAxioms `fromActualDriver
"""
    )
    # Run lake from its own project but set LEAN_PATH for the scratch object.
    env = dict(os.environ)
    libs = FORMAL / ".lake/build/lib/lean"
    env["LEAN_PATH"] = os.pathsep.join([str(where), str(libs)])
    lean = run(["lake", "env", "which", "lean"], FORMAL).strip()
    checker = run(["lake", "env", "which", "leanchecker"], FORMAL).strip()
    for command in ([lean, "-DwarningAsError=true", "-o", "Concrete.olean", "Concrete.lean"],
                    [checker, "Concrete"]):
        subprocess.run(command, cwd=where, env=env, check=True)
    refusal = run([cli, "build", "--release", *rehearsal_flags(cli), "--native-proofs"], bad, ok=False)
    if GOAL not in refusal or (bad / "target/release/witness.ofuda").exists():
        raise ValueError("mutant did not fail on its false source obligation")
    print(f"Independent kernel accepted {GOAL} with weights {weights} and rejected the strict mutation.")


if __name__ == "__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--kamotsu", type=Path, default=ROOT / "target/debug/kamotsu")
    arg.add_argument("--runner", type=Path, help="prebuilt native_kernel_audit executable")
    args = arg.parse_args()
    runner = core_witness.runner(args.runner)
    with tempfile.TemporaryDirectory(prefix="makoto-proof-audit-") as d:
        for coefficient in (2, 2**40):
            case = Path(d).resolve() / str(coefficient)
            audit(args.kamotsu.resolve(strict=True), runner, case, coefficient)
