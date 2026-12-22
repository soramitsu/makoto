"""Replay multi-root loans and two sets of 18 rules-2 obligations from actual Core calls."""
import argparse
from hashlib import sha256
from pathlib import Path
import json
import os
import shutil
import subprocess
import tempfile

import check
import production

HERE = Path(__file__).resolve().parent
MODULES = """Control Rules Soundness Words Values Loans Instructions SchemaSyntax Schema
ProjectedFields ProjectedRanges DynamicFootprint DynamicFrame MixedArgs DynamicLoans
DynamicRanges DynamicPairs WindowLoans MixedAdapter LoanRegions LoanWrites LoanBatch
LoanReadback LoanControls LoanAdapter LoanReplies LoanCore LoanExample""".split()
NAMES = ["Loans.Regions." + name for name in """
get_pack pack_inj Shape.refl Shape.trans Shape.indices Shape.replace Ready.again Applied.unique
Applied.cons ready_of_read separated Part.put_length Part.put_inside Part.put_outside
Ready.write Separated.symm Applied.reorder restore_ready filter_shared Recorded.checked
Recorded.restore_any Recorded.resume_any Applied.readback Recorded.readback Recorded.returned
Recorded.finish Reply.materialize Replies.recorded Replies.finish
Controls.wrong_length Controls.missing Controls.false_endpoint Controls.capacity
Controls.empty_at_end Controls.shared_ignored Controls.same_range Core.Routine.confluent Core.Routine.agrees
Core.Example.prepared Core.Example.returned Core.Example.replies Core.Example.restored Core.Example.overlap Core.Example.empty
""".split()]
for variant in ("Arrays", "Vector"):
    root = f"Loans.Regions.Core.Fixture.{variant}."
    NAMES += [root + name for name in """
    Baseline.accepted Baseline.execution Conflict.accepted Conflict.rejected
    Empty.accepted Empty.rejected Claims.conflict Claims.empty
    """.split()]
    NAMES += [root + f"Claims.goal{i}" for i in range(1, 19)]

# Recheck all raw terms, statement text, goal digests and the Core identity
# before inserting any statements in Lean source.
ARRAY_DIGESTS = {
    "Baseline": "000bca5699895148f68f3ef0f24a35684df2c4df2d27829639c9be97c306cdfa",
    "Conflict": "079a955c8b8f40b6ea0bcf22d84a9a38c6f32d37a7feae76376586978ac971f4",
    "Empty": "5291f110ce69be14a284243ffed2f86019723a77f928fd77a38249f4f94af4ec",
}
VECTOR_DIGESTS = {
    "Baseline": "62f01c2dca91d8c04fa325219841f784226179f0588bac9939a38edd42eaf1b5",
    "Conflict": "e1b4fff70a390d32a9db34f0596d46fe99c9ea7fff66eaa2f4cdaf23220b552d",
    "Empty": "7fff5e4041cefebd5f6700dfade824623e300d99fa0652175f46d2c4404789a3",
}
CASES = [
    ("Baseline", None, None, 2, 5, None),
    ("Conflict", b"&mut q[5]", b"&mut q[3]", 2, 3, "main::fan#s5.disjoint.3"),
    ("Empty", b"&mut p[0..2]", b"&mut p[0..0]", 0, 5, "main::fan#s5.precondition.1"),
]


def observed(name, raw, high, pos, vector):
    text = f"""
namespace {name}
private def witness : J := {production.tree(json.loads(raw))}
def raw : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
private theorem encoded : CoreBytes.encode 64 witness = some raw := by decide +kernel
private def decoded : Schema.Program :=
  (Schema.decode witness).getD ⟨"",[],[],[],[],[],[],[],none⟩
private theorem projected : CoreBytes.Projected raw Schema.decode decoded :=
  ⟨64,witness,encoded,by core_refl⟩
private theorem typed : signature decoded {str(vector).lower()} := by
  exact ⟨(decoded.fns[6]?).get (by core_refl),by core_refl,by core_refl,by core_refl⟩
private theorem checked : routine decoded 6 = some (sample {high} {pos}) := by core_refl
theorem accepted : ∃ p, CoreBytes.Projected raw Schema.decode p ∧
    signature p {str(vector).lower()} ∧ routine p 6 = some (sample {high} {pos}) :=
  ⟨decoded,projected,typed,checked⟩
"""
    args = "(x z : Six) (n : Nat)" if vector else "(x z : Six)"
    value = "(⟨z,some n⟩ : Buffer)" if vector else "(⟨z,none⟩ : Buffer)"
    if name == "Baseline":
        text += f"""
theorem execution {{p : Schema.Program}} (seen : CoreBytes.Projected raw Schema.decode p)
    {args} : ∃ code, routine p 6 = some code ∧
      ∀ gs, code.plan.loans.Perm gs →
        roots (code.resume (input x {value}) gs) = some (output x {value}) := by
  cases seen.unique projected
  exact ⟨_,checked,fun _ h => restored x {value} h⟩
"""
    elif name == "Conflict":
        text += f"""
theorem rejected {{p : Schema.Program}} (seen : CoreBytes.Projected raw Schema.decode p)
    {args} : ∃ code, routine p 6 = some code ∧ code.prepare (input x {value}) = none := by
  cases seen.unique projected
  exact ⟨_,checked,overlap x {value}⟩
"""
    else:
        text += f"""
theorem rejected {{p : Schema.Program}} (seen : CoreBytes.Projected raw Schema.decode p)
    {args} : ∃ code, routine p 6 = some code ∧
      (code.prepare (input x {value})).isSome = true ∧ code.invoke (input x {value}) = none := by
  cases seen.unique projected
  exact ⟨_,checked,Example.empty x {value}⟩
"""
    return text + f"end {name}\n"


def claims(name, data, expected, vector):
    rows = data["goals"]
    if name == "Baseline":
        lines = []
        for i, row in enumerate(rows, 1):
            more = "  simp [Makoto.Seq.len, Makoto.V2.list_slice] at *\n" if i >= 16 else ""
            lines.append(f"theorem goal{i} : {row['statement']} := by\n  intros\n{more}  omega")
        return "\n\n".join(lines)
    row, = [g for g in rows if g["id"] == expected]
    args = "0 2 2 4 2 3 3 5" if name == "Conflict" else "0 0 2 4 2 5 3 5"
    value = "⟨bytes,12⟩" if vector else "bytes"
    wf = "⟨by decide,by decide,valid⟩" if vector else "⟨rfl,valid⟩"
    more = "Makoto.V2.list_slice," if name == "Empty" else ""
    return f"""
theorem {name.lower()} : ¬ ({row['statement']}) := by
  intro h
  specialize h bytes {value} {args} ⟨rfl,valid⟩ {wf}
  simp [{more}Makoto.Seq.len,bytes] at h
"""


def check_profiles(tool, source, info, vector):
    """Check the selector at the original obligation, in addition to release and verify."""
    with tempfile.TemporaryDirectory(prefix="s1-coverage-") as tmp:
        pkg = Path(tmp)
        shutil.copyfile(HERE / "fixture/Kamotsu.toml", pkg / "Kamotsu.toml")
        (pkg / "src").mkdir()
        (pkg / "src/main.mkt").write_bytes(source)
        (pkg / "src/main.spec.mkt").write_bytes(b"")
        env = {**os.environ, "PATH": str(pkg / "empty"), "ELAN_HOME": str(pkg / "absent"),
               "KAMOTSU_EVIDENCE_CACHE": "off", "KAMOTSU_JOBS": "1"}
        output = subprocess.check_output([tool.resolve(strict=True), "--message-format", "json",
                                          "proof-coverage"], cwd=pkg, env=env)
    coverage, = [r for r in map(json.loads, output.splitlines()) if r["kind"] == "proof-coverage"]
    rows = coverage["obligations"]
    expected = [(g["id"], g["digest"], True) for g in info["goals"]]
    if [(r["id"], r["goal_digest"], r["replayed"]) for r in rows] != expected:
        raise ValueError("coverage differs from original ordered loan obligations")
    profile = "makoto-linear/4-vector-slice/1"
    selected = [r["id"] for r in rows if r["evidence_profile"] == profile]
    if selected != (["main::fan#s5.precondition.2"] if vector else []):
        raise ValueError(f"unexpected {profile} selection {selected}")
    print(f"{len(rows)} coverage rows replayed, {profile} used for {selected}", flush=True)


def generate(exe, work, tool):
    src = (HERE / "loan/main.mkt").read_bytes()
    runs = ["""import LoanExample
import Schema

namespace Makoto.S1.Loans.Regions.Core.Fixture
open NativeProof.CoreJson Windows Example
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
"""]
    goals = ["""import Makoto.V2

namespace Makoto.S1.Loans.Regions.Core.Fixture
private def bytes : List Int := [0,0,0,0,0,0]
private theorem valid : ∀ i : Int, 0 ≤ i → i < 6 →
    0 ≤ Makoto.Seq.get bytes i ∧ Makoto.Seq.get bytes i ≤ 255 := by
  intro i lo hi
  have options : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
"""]
    arrays = src.replace(b"Vec<u8>", b"[u8; 6]").replace(b"    requires q.len() == 6\n", b"")
    for variant, base, pins in (("Arrays", arrays, ARRAY_DIGESTS), ("Vector", src, VECTOR_DIGESTS)):
        runs.append(f"namespace {variant}")
        goals.append(f"namespace {variant}.Claims")
        for name, before, after, high, pos, expected in CASES:
            if before and base.count(before) != 1:
                raise ValueError(f"stale source control {name}")
            source = base.replace(before, after) if before else base
            raw, info = production.observe(exe, work, source, b"", aggregate=True, flow_count=18)
            if sha256(production.canonical(info)).hexdigest() != pins[name]:
                raise ValueError(f"changed {variant} {name} loan fixture or obligations")
            print(f"{variant} {name}: {len(raw)} Core bytes, {info['core']}", flush=True)
            if tool:
                if name == "Baseline":
                    check_profiles(tool, source, info, variant == "Vector")
                production.verify_release(tool, raw, info, sources=(source, b""),
                                          open_ids=[expected] if expected else [])
            runs.append(observed(name, raw, high, pos, variant == "Vector"))
            goals.append(claims(name, info, expected, variant == "Vector"))
        runs.append(f"end {variant}")
        goals.append(f"end {variant}.Claims")
    runs.append("end Makoto.S1.Loans.Regions.Core.Fixture\n")
    goals.append("end Makoto.S1.Loans.Regions.Core.Fixture\n")
    return "\n".join(runs), "\n".join(goals)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--kamotsu", type=Path)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if len(NAMES) != len(set(NAMES)):
        raise ValueError("duplicate loan conclusion")
    with tempfile.TemporaryDirectory(prefix="s1-regions-") as tmp:
        directory = Path(tmp)
        exe = production.observer(directory, HERE / "production.rs", args.release,
                                  extra_crates=("makoto_core", "serde_json"))
        fixture, goals = generate(exe, directory, args.kamotsu)
        check.prepare(directory, check.SUPPORT, MODULES, args.jobs)
        for module, source in (("LoanObserved", fixture), ("LoanClaims", goals)):
            (directory / f"{module}.lean").write_text(source, encoding="utf-8")
            check.replay(directory, module)
        check.audit(directory, ["AxiomCheck", "LoanControls", "LoanObserved", "LoanClaims"], NAMES)


if __name__ == "__main__":
    main()
