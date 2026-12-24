"""Check complete S1 programs and refute AllGoals on three changed Core bodies."""

import argparse
from hashlib import sha256
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import check
import nested_loans as nested

BRIDGES = ["NestedLoanProgram" + tail for tail in ("Claims", "Locals", "", "Table", "Refusal")]
PROOFS = """
octet valid wellFormed helperBounds inferred wp_emit checkedZero helperRun
wp_next helperGoals entering posted restoreCaller fanGoals allGoals correct inputUnique full
wp_source necessary noOverlap noPastEnd noEmpty
""".split()
REFUSED = {"Overlap": "noOverlap", "PastEnd": "noPastEnd", "Empty": "noEmpty"}


def linked(name, copy, high, pos):
    flag = str(copy).lower()
    expected = f"code {flag} {high} {pos}"
    if name in REFUSED:
        conclusion = f"¬ AllGoals (Bridge.program env {flag} f)"
        proof = f"Bridge.{REFUSED[name]} env"
    else:
        conclusion = f"Bridge.Full (Bridge.program env {flag} f) env {flag} f"
        proof = f"Bridge.full declared {flag}"
    return f"""
private theorem table : Bridge.project decoded = some ({flag},env,{expected}) := by core_refl

theorem linked {{p : Schema.Program}} (seen : CoreBytes.Projected raw Schema.decode p) :
    ∃ f, Bridge.project p = some ({flag},env,f) ∧ f = {expected} ∧
      Declared env row pair ∧ {conclusion} := by
  cases seen.unique projected
  exact ⟨_,table,rfl,declared,{proof}⟩
"""


def bridge(runs):
    # Keep the proofs beside the private declaration and projection witnesses.
    names = ["Loans.Nested.Fixture.Bridge." + name for name in PROOFS]
    for name, _, copy, high, pos, _ in nested.cases():
        marker = f"\nend {name}\n"
        if runs.count(marker) != 1:
            raise ValueError(f"missing or repeated namespace {name}")
        runs = runs.replace(marker, linked(name, copy, high, pos) + marker)
        names.append(f"Loans.Nested.Fixture.{name}.linked")
    return "import NestedLoanProgramRefusal\n" + runs, names


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", action="store_true")
    parser.add_argument("--jobs", type=int, choices=range(1, 6), default=1)
    parser.add_argument("--kamotsu", type=Path, help="recheck native releases and refusals")
    args = parser.parse_args()
    version = (check.LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    if not subprocess.check_output(["lean", "--version"], text=True).startswith(f"Lean (version {version},"):
        raise SystemExit(f"expected Lean {version}")
    with TemporaryDirectory(prefix="s1-nested-program-") as tmp:
        work = Path(tmp)
        tool = None
        if args.kamotsu:
            tool = work / "kamotsu"
            shutil.copy2(args.kamotsu.resolve(strict=True), tool)
            tool.chmod(0o555)
            digest = sha256(tool.read_bytes()).hexdigest()
            print(f"Frozen kamotsu sha256 {digest}", flush=True)
        exe = nested.production.observer(work, nested.HERE / "production.rs", args.release,
                                         extra_crates=("makoto_core", "serde_json"))
        runs, claims, original = nested.generate(exe, work, tool)
        runs, extra = bridge(runs)
        names = original + extra
        if len(names) != len(set(names)):
            raise ValueError("duplicate audit conclusion")
        check.SUPPORT[nested.SUPPORT] = check.LEAN / "Makoto/Proof/Termination.lean"
        check.prepare(work, check.SUPPORT, nested.MODULES, args.jobs)
        (work / "NestedLoanClaims.lean").write_text(claims, encoding="utf-8")
        check.replay(work, "NestedLoanClaims")
        for module in BRIDGES:
            shutil.copyfile(nested.HERE / f"{module}.lean", work / f"{module}.lean")
            check.replay(work, module)
        (work / "NestedLoanProgramObserved.lean").write_text(runs, encoding="utf-8")
        check.replay(work, "NestedLoanProgramObserved")
        check.audit(work, ["AxiomCheck", "NestedLoanControls", "NestedLoanProgramObserved"], names)
        if tool and sha256(tool.read_bytes()).hexdigest() != digest:
            raise ValueError("compiler changed during audit")


if __name__ == "__main__":
    main()
