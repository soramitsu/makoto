"""Replay symbolic calls and independently check all fixture goals on their source domains.

Run under lake env after building the audit modules. The witness table interprets
this one program by hand. Its domains do not come from the released hypotheses.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import dag_witness as dag
from fixture_cli import rehearsal_flags
from linked_goals import prove_module
from mixed_receipt import release_compiler
import receipt_identity as identity


MANIFEST = """[package]
name = "symbolic"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[library]
modules = ["window"]
"""

# Witnesses in the emitted binder order. At zero advance returns 9 and
# writes 17. Otherwise it returns the old input and writes its successor.
X, NEXT, TWICE = "x0_x", "x0_x + 1", "x0_x + 2"
RESULT = "if x0_x = 0 then 9 else x0_x"
POST = "if x0_x = 0 then 17 else x0_x + 1"
BOTH = [RESULT, POST, POST, RESULT, "decide (x0_x = 0)", "17", X, NEXT, NEXT, NEXT, NEXT]
SINGLE = [X, X, NEXT, NEXT, X, "false", "17", X, NEXT, NEXT, NEXT, NEXT]
DOUBLE = [*SINGLE, NEXT, TWICE, TWICE, NEXT, "false", "17", NEXT, TWICE, TWICE, TWICE, TWICE, NEXT]
ALL = "0 ≤ x0_x ∧ x0_x < 1000"
POS = "0 < x0_x ∧ x0_x < 1000"
CHAIN = "0 < x0_x ∧ x0_x < 999"
GUARDED = f"0 ≤ x0_x ∧ x0_x ≤ 4294967295 ∧ (x0_active = true → {POS})"

# Source site, allowed inputs, locals, symbolic selector and intended claim.
# Compare conclusions before assuming any premises or choosing witnesses.
SITES = [
    ("inc#s0.overflow.1", ALL, [], False, "0 ≤ x0_x + 1 ∧ x0_x + 1 ≤ 4294967295"),
    ("advance#s5.precondition.1", POS, ["false", X], False, "x0_x < 1000"),
    ("wrapper#s0.precondition.1", ALL, [], False, "x0_x < 1000"),
    ("wrapper#s1.postcondition.1", ALL, BOTH, True, "x0_x = 0 → t0_0 = 9 ∧ x1_x = 17"),
    ("wrapper#s1.postcondition.2", ALL, BOTH, True, "x0_x ≠ 0 → t0_0 = x0_x ∧ x1_x = x0_x + 1"),
    ("inspect#s1.precondition.1", ALL, [X], False, "x0_v < 1000"),
    ("inspect#s5.assert.1", POS, [*SINGLE, X, "true"], True, "x0_y = x0_x"),
    ("inspect#s6.assert.1", POS, [*SINGLE, X, "true"], True, "x1_v = x0_x + 1"),
    ("chain#s1.precondition.1", CHAIN, [X], False, "x0_v < 1000"),
    ("chain#s2.precondition.1", CHAIN, SINGLE, True, "x1_v < 1000"),
    ("chain#s4.assert.1", CHAIN, DOUBLE, True, "x0_again = x0_x + 1 ∧ x2_v = x0_x + 2"),
    ("guarded#s2.precondition.1", f"x0_active = true ∧ {POS}", [X], False, "x0_v < 1000"),
    ("guarded#s3.assert.1", GUARDED, [*SINGLE, "if x0_active then x0_x + 1 else x0_x"], True,
     "(x0_active = true → x2_v = x0_x + 1) ∧ (¬ (x0_active = true) → x2_v = x0_x)"),
]


def reached(statement, site, domain, witnesses):
    """Conjoin every premise and the conclusion under the same local valuation."""
    head, *facts, claim = statement.splitlines()
    guarded = site.startswith("guarded#")
    inputs = "(x0_x : Int)" + (" (x0_active : Bool)" if guarded else "")
    match = re.fullmatch(r"∀ " + re.escape(inputs) + r"((?: \(\w+ : (?:Int|Bool)\))*),", head)
    if not match or match[1].count(":") != len(witnesses) or len(facts) < 2:
        raise ValueError(f"unexpected binders or hypotheses at {site}")
    terms = []
    for i, fact in enumerate(facts, 1):
        premise = re.fullmatch(rf"  \(h{i} : (.+)\) →", fact)
        if not premise:
            raise ValueError(f"unexpected hypothesis at {site}: {fact}")
        terms.append(f"({premise[1]})")
    terms.append(f"({claim.strip()})")
    goal = f"∀ {inputs}, ({domain}) →\n  "
    proof = "  intro x0_x" + (" x0_active" if guarded else "") + " _\n"
    if witnesses:
        goal += f"∃{match[1]},\n  "
        proof += "  refine ⟨" + ", ".join(witnesses) + ", ?_⟩\n"
    return goal + " ∧\n  ".join(terms), proof + "  grind"


def audit_source(archive, statements):
    manifest = json.loads(archive.read_bytes())
    if manifest["assumptions"] != [] or manifest["toolchain"]["saniwa_profile"] != identity.PROFILE_4:
        raise ValueError("expected an assumption-free profile 4 release")
    lines = ["namespace SymbolicReceipt"]
    for i, (row, (name, stmt), spec) in enumerate(zip(manifest["obligations"], statements, SITES, strict=True)):
        site, domain, witnesses, symbolic, expected = spec
        key = identity.file_key(row["evidence"])
        cert = json.loads((archive.with_suffix(".evidence") / key).read_bytes())
        profile = identity.SYMBOLIC_MODELS if symbolic else identity.PROFILE_4
        if (name != f"window::{site}" or row["id"] != name or cert["profile"] != profile
                or ("prepared" in cert) != symbolic or (symbolic and cert["prepared"] is not True)):
            raise ValueError(f"unexpected obligation or selector at {site}")
        goal, proof = reached(stmt, site, domain, witnesses)
        binders, *_, claim = stmt.splitlines()
        lines.extend([f"-- {name}",
                      f"theorem claim{i} : {binders} ({claim.strip()}) ↔ ({expected}) := by\n  intros\n  rfl",
                      f"theorem source{i} : {stmt} := by\n  intros\n  grind",
                      f"theorem reached{i} : {goal} := by\n{proof}",
                      f"run_cmd checkNativeProofAxioms `SymbolicReceipt.claim{i}",
                      f"run_cmd checkNativeProofAxioms `SymbolicReceipt.source{i}",
                      f"run_cmd checkNativeProofAxioms `SymbolicReceipt.reached{i}"])
        if site == "wrapper#s1.postcondition.1":
            # An inconsistent model still proves the implication, but cannot
            # cover even the zero input. Check both outcomes with the same parser.
            bad, count = re.subn(r"(?m)^  \(h3 : .+\) →$", "  (h3 : False) →", stmt)
            if count != 1:
                raise ValueError("missing wrapper model premise")
            impossible, _ = reached(bad, site, domain, witnesses)
            lines.extend([f"theorem vacuous : {bad} := by\n  intros\n  grind",
                          f"theorem unreachableInput : ¬ ({impossible}) := by",
                          "  intro h\n  specialize h 0 (by decide)\n  simp at h",
                          "run_cmd checkNativeProofAxioms `SymbolicReceipt.vacuous",
                          "run_cmd checkNativeProofAxioms `SymbolicReceipt.unreachableInput"])
    lines.append("end SymbolicReceipt")
    return "\n\n".join(lines) + "\n"


def regression_tests():
    tests = ["symbolic_models_replay_open_calls_with_guards_and_mutable_results",
             "symbolic_models_discard_partial_returns_but_preserve_congruence"]
    binary = dag.cargo_executable(["test", "--release", "--locked", "--offline", "-p", "kamotsu",
                                   "--test", "native_proofs", "--no-run"], "test")
    result = subprocess.run([binary, "--exact", *tests, "--test-threads=2", "--color=never"],
                            cwd=dag.ROOT / "crates/kamotsu", text=True, stdout=subprocess.PIPE)
    print(result.stdout, flush=True)
    result.check_returncode()
    for test in tests:
        if f"test {test} ... ok" not in result.stdout.splitlines():
            raise ValueError(f"missing symbolic integration test result for {test}")


def main():
    regression_tests()
    with tempfile.TemporaryDirectory(prefix="makoto-symbolic-receipt-") as tmp:
        work = Path(tmp).resolve()
        compiler = shutil.copy2(release_compiler(), work / "kamotsu")
        harness = shutil.copy2(dag.lib_test_harness(), work / "observer")
        package = work / "package"
        (package / "src").mkdir(parents=True)
        (package / "Kamotsu.toml").write_text(MANIFEST)
        shutil.copyfile(Path(__file__).with_name("symbolic_window.mkt"), package / "src/window.mkt")
        native = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "ELAN"))}
        native.update(PATH="/usr/bin:/bin:/usr/sbin:/sbin", HOME=str(work), KAMOTSU_EVIDENCE_CACHE="off")
        artifact = package / "target/release/symbolic"
        archive = artifact.with_suffix(".ofuda")
        flags = rehearsal_flags(compiler)
        subprocess.run([compiler, "build", "--release", *flags], cwd=package, env=native, check=True)
        subprocess.run([compiler, "verify", *flags, archive, artifact], cwd=package, env=native, check=True)
        statements = identity.audit(package, archive, harness)
        env = dict(os.environ, LEAN_PATH=str(work) + os.pathsep + os.environ["LEAN_PATH"])
        prove_module(work, "SymbolicReceipt", "", audit_source(archive, statements), env)
        print(f"Replayed {len(statements)} original statements, intended conclusions and source-domain witnesses. "
              "The inconsistent premise proved the implication and failed the input coverage test.")


if __name__ == "__main__":
    main()
