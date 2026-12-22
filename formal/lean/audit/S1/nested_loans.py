"""Reobserve nested Core loans, check all original claims and replay the Lean proof."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import check
import loan_regions
import production

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "nested_loan"
SUPPORT = "Makoto.Proof.Termination"
MODULES = [m for m in loan_regions.MODULES if m not in {"LoanControls", "LoanExample"}] + [
    "NestedLoan" + name for name in """
    Paths Writes Views Access Actions Batch Types Finish Typed Call Fixture FixtureTypes Controls
    """.split()
]
NAMES = """
Node.children Node.inject child_put window_put At.width At.written Path.Apart.symm Linked.apart
At.extractChild At.slice At.kept At.commute Supported.resolve Linked.descends Linked.align Linked.stable
Focus.viewed Focus.replay focus_of_read Focus.assigns Focus.writes Repack.exposes Repack.live
At.transferWidth Exposes.materialize Input.step Action.restore Fixed.after Fixed.link
Separated.symm Separated.paths Focus.off Focus.updated Input.after Action.readback Action.swap
pending Pending.reorder Pending.tail Pending.walk Walk.restores Pending.agrees Pending.readback
restore_any Typed.sequence Projects.image Formal.input Formal.output Linked.insert read_insert
Replies.returned Input.result finish routine Input.typed Action.typed Walk.typed typedFinish
setup goals sound
""".split() + ["Fixture." + name for name in """
prepared invoked replies executed overlap pastEnd empty
Declared.rowTyped Declared.call Declared.answers Declared.correct
""".split()] + ["Controls." + name for name in """
prepared replies capacities sameIndex prefixConflict unstableIndex reversed endEmpty
nonTerminal wrongLength missing unreadable wrongType overflow
""".split()]

# The canonical inventories include Core identity, every ordered goal ID,
# raw terms, original statement spelling and statement digest. Check these
# pins before treating any text from the observer as a Lean declaration.
PINS = {
    "Baseline": "ef914a6cb70882afa8edea03a9d56073a537ac3ffa6202e1485eeff8249e7198",
    "Overlap": "ada9b2558bbc35c473cfaa7de450f2e9f1368ac64b00d6f4cdf19bc0765543b2",
    "PastEnd": "4021bef0e543808beadb9382088beea2e33ae8d06d70353b6ce64200baa1911e",
    "Copy": "f8292e877cd96c225e06b7cf9a0a08ba61db49ca406da95271090c0caf04c4cd",
    "Empty": "5b50568fd59a2f0ca699acd851ffdd8fdad6d0e2eab4f71fdc49d6b73dc3f749",
}
FIRST = "main::fan#s3.precondition.1"
SECOND = "main::fan#s3.precondition.2"
OVERLAP = "main::fan#s3.disjoint.1"
END = "main::fan#s1.bounds.1"
# False statement, concrete counterexample parameters after the pair.
FALSE = {
    "Overlap": (OVERLAP, "0 2 1 0 2"),
    "PastEnd": (END, "0 2"),
    "Empty": (FIRST, "0 0 2 0 2"),
}


def change(src, before, after):
    if src.count(before) != 1:
        raise ValueError(f"stale source control {before!r}")
    return src.replace(before, after)


def cases():
    full = (SOURCE / "main.mkt").read_bytes()
    simple = change(full, b"""
    requires a.len() > 0
    requires d.len() > 0
{
    a[0] = d[0];""", b" {")
    yield "Baseline", simple, False, 2, 2, []
    yield "Overlap", change(simple, b"left.bytes[2]", b"left.bytes[1]"), False, 2, 1, [OVERLAP]
    yield "PastEnd", change(simple, b"left.bytes[2]", b"left.bytes[6]"), False, 2, 6, [END]
    yield "Copy", full, True, 2, 2, []
    yield "Empty", change(full, b"left.bytes[0..2]", b"left.bytes[0..0]"), True, 0, 2, [FIRST]


def observed(name, raw, copy, high, pos):
    flag = str(copy).lower()
    expected = f"code {flag} {high} {pos}"
    text = f"""
namespace {name}

private def witness : J := {production.tree(json.loads(raw))}
def raw : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
private theorem encoded : CoreBytes.encode 64 witness = some raw := by decide +kernel
private def decoded : Schema.Program :=
  (Schema.decode witness).getD ⟨"",[],[],[],[],[],[],[],none⟩
private theorem projected : CoreBytes.Projected raw Schema.decode decoded :=
  ⟨64,witness,encoded,by core_refl⟩
private def env := (context decoded).get (by core_refl)
private def row := (structureAt decoded 0).get (by core_refl)
private def pair := (structureAt decoded 1).get (by core_refl)
private theorem declared : Declared env row pair := by constructor <;> core_refl
private theorem checked : Regions.Core.routine decoded 6 = some ({expected}) := by core_refl

theorem accepted : ∃ p, CoreBytes.Projected raw Schema.decode p ∧
    context p = some env ∧ Declared env row pair ∧
    Regions.Core.routine p 6 = some ({expected}) :=
  ⟨decoded,projected,by core_refl,declared,checked⟩
"""
    if name in ("Baseline", "Copy"):
        statement = f"Correct env f {flag} x y"
        proof = f"declared.correct {flag} x y"
    elif name == "Empty":
        statement = "(f.prepare (input x y)).isSome = true ∧ f.invoke (input x y) = none"
        proof = "Fixture.empty x y"
    else:
        statement = "f.prepare (input x y) = none"
        proof = ("Fixture.overlap" if name == "Overlap" else "Fixture.pastEnd") + " x y"
    return text + f"""
theorem execution {{p : Schema.Program}} (seen : CoreBytes.Projected raw Schema.decode p)
    (x y : Row) : ∃ f, Regions.Core.routine p 6 = some f ∧ context p = some env ∧
      {statement} := by
  cases seen.unique projected
  exact ⟨_,checked,by core_refl,{proof}⟩

end {name}
"""


PREAMBLE = """import NestedLoanFixtureTypes
import Schema

namespace Makoto.S1.Loans.Nested.Fixture
open NativeProof.CoreJson Windows
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

private def structureAt (p : Schema.Program) (id : Nat) : Option Schema.StructDef := do
  let .Struct d ← p.types[id]? | none
  return d
"""

CLAIMS = """
namespace Makoto.S1.Loans.Nested.Fixture.Claims

private def bytes : List Int := [0,0,0,0,0,0]
private def sample : MakotoPkg.m_main.T_Pair := ⟨⟨bytes,0⟩,⟨bytes,0⟩⟩
private theorem valid : ∀ i : Int, 0 ≤ i → i < 6 →
    0 ≤ Makoto.Seq.get bytes i ∧ Makoto.Seq.get bytes i ≤ 255 := by
  intro i lo hi
  have options : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
"""


def claims(name, info):
    lines = [f"namespace {name}"]
    bad, args = FALSE.get(name, (None, None))
    for i, row in enumerate(info["goals"], 1):
        statement = row["statement"]
        if row["id"] == bad:
            ops = "Makoto.V2.list_slice," if bad == FIRST else ""
            lines.append(f"""
theorem goal{i} : ¬ ({statement}) := by
  intro h
  specialize h sample {args} ⟨⟨⟨rfl,valid⟩,by decide⟩,⟨⟨rfl,valid⟩,by decide⟩⟩
  simp [Makoto.Seq.len,{ops}sample,bytes] at h
""")
        else:
            simplify = ""
            if row["id"] in (FIRST, SECOND):
                simplify = "  simp [Makoto.Seq.len,Makoto.V2.list_slice] at *\n"
            lines.append(f"theorem goal{i} : {statement} := by\n  intros\n{simplify}  omega")
    return "\n\n".join([*lines, f"end {name}"])


def coverage(tool, source, *, reject=False):
    """Check the original source with both Lean and the evidence cache unavailable."""
    with TemporaryDirectory(prefix="nested-coverage-") as tmp:
        package = Path(tmp)
        shutil.copyfile(HERE / "fixture/Kamotsu.toml", package / "Kamotsu.toml")
        (package / "src").mkdir()
        (package / "src/main.mkt").write_bytes(source)
        (package / "src/main.spec.mkt").write_bytes(b"")
        env = {**os.environ, "PATH": str(package / "empty"), "ELAN_HOME": str(package / "absent"),
               "KAMOTSU_EVIDENCE_CACHE": "off", "KAMOTSU_JOBS": "1"}
        result = subprocess.run([tool, "--message-format", "json", "proof-coverage"],
                                cwd=package, env=env, capture_output=True)
        if result.returncode != int(reject):
            raise ValueError(f"unexpected coverage exit {result.returncode}: {result.stderr[-800:]!r}")
        rows = list(map(json.loads, result.stdout.splitlines()))
        reports = [r for r in rows if r["kind"] == "proof-coverage"]
        if reject:
            errors = [r for r in rows if r["kind"] == "diagnostic" and r["severity"] == "error"]
            if reports or [r["code"] for r in errors] != ["E0654", "E0654"] or any(
                    "`[u8]`" not in r["message"] or "`[u8; 2]`" not in r["message"] for r in errors):
                raise ValueError(f"expected two nested reference type errors, got {errors}")
            print("Rejected both attempts to pass ranges as fixed arrays (E0654)", flush=True)
            return None
        report, = reports
        return report["obligations"]


def generate(exe, work, tool):
    definitions = (SOURCE / "Definitions.lean.inc").read_text(encoding="utf-8")
    if sha256(definitions.encode()).hexdigest() != "41eb46c8455ff6e0e9a4644968d6293240127efb57098e27b005fb085add2c30":
        raise ValueError("review the changed row and pair declarations")
    runs = [PREAMBLE]
    goals = ["import Makoto.V2\n" + definitions, CLAIMS]
    names = list(NAMES)
    for name, source, copy, high, pos, missing in cases():
        count = 10 if copy else 6
        raw, info = production.observe(exe, work, source, b"", aggregate=True,
                                       flow_count=count, definitions=definitions)
        if sha256(production.canonical(info)).hexdigest() != PINS[name]:
            raise ValueError(f"changed {name} Core or obligations")
        print(f"Nested {name} {len(raw)} Core bytes, {count} goals, {info['core']}", flush=True)
        if tool:
            actual = coverage(tool, source)
            expected = [(g["id"], g["digest"], g["id"] not in missing) for g in info["goals"]]
            if [(r["id"], r["goal_digest"], r["replayed"]) for r in actual] != expected:
                raise ValueError(f"unexpected ordered coverage for {name}")
            profile = "makoto-linear/4-field-slice/1"
            selected = [r["id"] for r in actual if r.get("evidence_profile") == profile]
            if selected != ([FIRST, SECOND] if name == "Copy" else [SECOND] if name == "Empty" else []):
                raise ValueError(f"unexpected field-slice selection for {name}")
            production.verify_release(tool, raw, info, sources=(source, b""), open_ids=missing,
                                      definitions=definitions)
        runs.append(observed(name, raw, copy, high, pos))
        goals.append(claims(name, info))
        names += [f"Fixture.{name}.{t}" for t in ("accepted", "execution")]
        names += [f"Fixture.Claims.{name}.goal{i}" for i in range(1, count + 1)]
    if tool:
        full = (SOURCE / "main.mkt").read_bytes()
        wrong = change(full, b"a: &mut [u8]", b"a: &mut [u8; 2]")
        wrong = change(wrong, b"d: &[u8]", b"d: &[u8; 2]")
        wrong = change(wrong, b"    requires a.len() > 0\n    requires d.len() > 0\n", b"")
        coverage(tool, wrong, reject=True)
    runs.append("end Makoto.S1.Loans.Nested.Fixture\n")
    goals.append("end Makoto.S1.Loans.Nested.Fixture.Claims\n")
    return "\n".join(runs), "\n".join(goals), ["Loans.Nested." + n for n in names]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", action="store_true")
    parser.add_argument("--jobs", type=int, choices=range(1, 6), default=1)
    parser.add_argument("--kamotsu", type=Path, help="verify release, locked rebuild and refusals")
    args = parser.parse_args()
    version = (check.LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    if not subprocess.check_output(["lean", "--version"], text=True).startswith(f"Lean (version {version},"):
        raise SystemExit(f"expected Lean {version}")
    tool = args.kamotsu.resolve(strict=True) if args.kamotsu else None
    with TemporaryDirectory(prefix="s1-nested-") as tmp:
        work = Path(tmp)
        if tool:
            private = work / "kamotsu"
            shutil.copy2(tool, private)
            private.chmod(0o555)
            digest = sha256(private.read_bytes()).hexdigest()
            print(f"Frozen kamotsu sha256 {digest}", flush=True)
            tool = private
        exe = production.observer(work, HERE / "production.rs", args.release,
                                  extra_crates=("makoto_core", "serde_json"))
        runs, goals, names = generate(exe, work, tool)
        if len(names) != len(set(names)):
            raise ValueError("duplicate audit conclusion")
        check.SUPPORT[SUPPORT] = check.LEAN / "Makoto/Proof/Termination.lean"
        check.prepare(work, check.SUPPORT, MODULES, args.jobs)
        for module, source in (("NestedLoanObserved", runs), ("NestedLoanClaims", goals)):
            (work / f"{module}.lean").write_text(source, encoding="utf-8")
            check.replay(work, module)
        check.audit(work, ["AxiomCheck", "NestedLoanCall", "NestedLoanControls", "NestedLoanObserved",
                          "NestedLoanClaims"], names)
        if tool and sha256(tool.read_bytes()).hexdigest() != digest:
            raise ValueError("compiler changed during audit")


if __name__ == "__main__":
    main()
