"""Replay the scalar verifier without externally supplied mode or per-goal advice."""
import argparse
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import corevc_verified as checked
from corevc_verified import archive, base

SHARED = ("CoreVCNativeAuto", "CoreVCNativeOutcomes")
PROOF = "CoreVCNativeAutomatic"
EXERCISE = "CoreVCNativeAutoExercise"
PIN = "748dc88af9c6324d6c25f71e03d2af5039225ff1b3bd8fc11d87c9d4c6bc6a17"


def candidate(i, g, t, *, joins=False):
    """Propose literal intermediate forms to bound kernel reduction. Lean
    proves compilation, generated rows and checking for these literal forms."""
    src = t["mixedSource"]
    parsed = base.mixed.mixed_statement.render(src, t["goal"], g["statement"])
    ids = {int(base.mixed.core.natural(j)): k for k, (j, _) in enumerate(src["binders"])}
    if len(ids) != len(src["binders"]) or any(ty not in ("Int", "Bool") for _, ty in src["binders"]):
        raise ValueError("bad declaration")
    ds = base.ARR(f"({k},.{ty.lower()})" for k, (_, ty) in enumerate(src["binders"]))
    def rename(term):
        return re.sub(r"\.var (\d+)", lambda m: ".var " + str(ids[int(m.group(1))]), term.lean)
    ps = base.ARR(map(rename, parsed.premises))
    fuel, budget = base.limits(t, joins=joins)
    planner = "Mixed" if joins else "Auto"
    return f"""
namespace Automatic{i}
open Goal{i}
def suggestion : Plan := {planner}.estimate Goal{i}.goal ws
def decls : List MixedDeclarations.Decl := {ds}
def assumptions : List RawGround.Raw := {ps}
def wanted : RawGround.Raw := {rename(parsed.claim)}
def lowered : Input :=
  ⟨⟨Goal{i}.goal.binders,decls,rfl,rfl⟩,assumptions,wanted,32,suggestion.hints,{fuel},{budget}⟩
theorem compiled : Verify.compile suggestion Goal{i}.goal = some lowered := by core_refl
theorem fits : MixedVisitLimits.eligible wanted assumptions = true := by
  simp only [MixedVisitLimits.eligible,MixedVisitLimits.trace,wanted,assumptions,List.flatMap_cons,
    List.flatMap_nil,MixedVisitLimits.hypothesis_root,MixedVisitLimits.term]
  decide +kernel

theorem reduced :
    pack (MixedGoal.prepareSource decls wanted assumptions 32 .disabled
      suggestion.hints {fuel}) = pack (some ({len(ids)},rows)) := by
  rw [prepared _ _ _ _ _ _ fits]
  decide +kernel

theorem accepted : one kernel base Goal{i}.goal receipt suggestion = true := by
  refine one_iff.mpr ⟨lowered,compiled,?_⟩
  have prior := Goal{i}.accepted
  change MixedReceipt.replayPrepared (MixedGoal.prepareSource ds claim ps 32 .disabled hints {fuel})
    kernel {budget} original e receipt.bytes = some () at prior
  change MixedReceipt.replayPrepared (MixedGoal.prepareSource decls wanted assumptions
    32 .disabled suggestion.hints {fuel}) kernel {budget} original e receipt.bytes = some ()
  rw [replay_rows routed regenerated] at prior
  rw [replay_rows routed reduced]
  exact prior

theorem selected : {planner}.suggest Goal{i}.goal receipt = some suggestion := by
  rw [{planner}.suggest,routed]
  rfl
end Automatic{i}
"""


def instance(bundle, table):
    ns, _, count = checked.MODES[table]
    folder = bundle / "s1" / table
    info = json.loads((folder / "inventory.json").read_bytes())
    parts = [f"""import CoreVCNativeOutcomes
import CoreVCNativePacket
namespace {base.NS}.Example.Verified
open Bridge Verify NativeProof EvidenceReplay Windows
open Makoto.S1.CoreVC.{ns}
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000
"""]
    series = "rfl"
    choices = []
    for i, g in enumerate(info["goals"]):
        trace = json.loads((folder / f"trace{i}.json").read_bytes())
        parts.append(candidate(i, g, trace))
        choices.append(f"Auto.plans,Automatic{i}.selected")
    for i in reversed(range(count)):
        series = f"(Bool.and_eq_true _ _ |>.mpr ⟨Automatic{i}.accepted,{series}⟩)"
    opts = base.ARR(f"Automatic{i}.suggestion" for i in range(count))
    goals = base.ARR(f"Goal{i}.goal" for i in range(count))
    receipts = base.ARR(f"Goal{i}.receipt" for i in range(count))
    parts.append(f"""
def suggestions : List Plan := {opts}
theorem generated : (Auto.mode prog).goals prog 32 = some observed.goals := by core_refl
theorem selected : Auto.plans observed.goals packet.receipts = some suggestions := by
  change Auto.plans {goals} {receipts} = some suggestions
  rw [{','.join(choices)},Auto.plans]
  rfl

theorem automatic : Auto.check kernel packet = true := by
  have va : Verify.accepts kernel (Auto.mode prog) 32 packet ⟨256,json,suggestions⟩ = true := by
    refine verify_iff.mpr ⟨?_,prog,observed.goals,decoded,mode_iff.mpr ⟨generated,?_⟩,?_⟩
    · change CoreBytes.encode 256 json = some (packBytes octets)
      rw [packed,encoded]
    · exact (mode_iff.mp (show chosen.accepts prog 32 observed = true from matched)).2
    · exact {series}
  have h : Auto.inspect kernel packet = some true := by
    simp only [Auto.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
    exact ⟨json,parsed,prog,decoded,observed.goals,generated,suggestions,selected,va⟩
  rw [Auto.check,h]
  rfl

theorem total : Auto.Correct prog :=
  (Auto.total automatic).2 prog
    (show CoreBytes.Projected (packBytes octets) Schema.decode prog from
      ⟨256,json,by rw [packed,encoded],decoded⟩)

#print axioms automatic
#print axioms total
end {base.NS}.Example.Verified
""")
    return "\n".join(parts)

AUDIT = checked.audit((*SHARED, PROOF), ("Auto.total", "Example.Verified.automatic", "Example.Verified.total"))


@dataclass(frozen=True)
class Replay:
    name: str
    previous: str
    previous_hash: str
    pin: str
    shared: tuple[str, ...]
    proof: str
    exercise: str
    generate: Callable[[Path, str], str]
    audit: str

    def sources(self):
        return {name: sha256((base.HERE / (name + ".lean")).read_bytes()).hexdigest()
                for name in (*self.shared, self.exercise)}

    def packet(self, root, bundle, table):
        folder = root / table
        code = self.generate(bundle, table)
        (folder / (self.proof + ".lean")).write_text(code)
        logs = archive.replay(root, (table, self.proof))
        audit = checked.local(root, table, ["--stdin"], self.audit)
        exercise = self.exercise + ".lean"
        shutil.copyfile(base.HERE / exercise, folder / exercise)
        result = checked.local(root, table, ["--run", exercise])
        print(table, audit, result, flush=True)
        return dict(source=sha256(code.encode()).hexdigest(), reports=logs, audit=audit, result=result)

    def append(self, root, bundle, jobs, previous):
        if sha256(encode(previous)).hexdigest() != self.previous_hash:
            raise ValueError(f"different {self.previous} report")
        reports = {}
        for name in self.shared:
            rel = name + ".lean"
            shutil.copyfile(base.HERE / rel, root / archive.COMMON / rel)
            reports[name] = archive.replay(root, (archive.COMMON, name))
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            tasks = {key: pool.submit(self.packet, root, bundle, key) for key in checked.MODES}
            results = {key: task.result() for key, task in tasks.items()}
        return {self.previous: previous, "reports": reports, "sources": self.sources(), "cases": results}

    def validate(self, bundle, raw):
        if sha256(raw).hexdigest() != self.pin:
            raise ValueError(f"different {self.name} report")
        info = json.loads(raw)
        if info["sources"] != self.sources():
            raise ValueError(f"different {self.name} verifier")
        for table in checked.MODES:
            expected = sha256(self.generate(bundle, table).encode()).hexdigest()
            if info["cases"][table]["source"] != expected:
                raise ValueError(f"different {table} {self.name} proof")
        return encode(info[self.previous])


def encode(info):
    return (json.dumps(info, sort_keys=True, indent=2) + "\n").encode()


AUTO = Replay("automatic", "verified", checked.PIN, PIN, SHARED, PROOF, EXERCISE, instance, AUDIT)


def offline(bundle, report, steps):
    raw = report.read_bytes()
    for step in reversed(steps):
        raw = step.validate(bundle, raw)
    with tempfile.TemporaryDirectory(prefix="scalar-report-") as tmp:
        prior = Path(tmp) / "verified.json"
        prior.write_bytes(raw)
        checked.offline(bundle, prior)
    for step in steps:
        print(f"Checked the {step.name} verifier sources and all four proof bindings without Lean.")


def main(description=__doc__, steps=(AUTO,)):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=2, choices=range(1, 9))
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--report", type=Path)
    output.add_argument("--check-report", type=Path)
    args = parser.parse_args()
    bundle = args.bundle.resolve(strict=True)
    if args.check_report:
        offline(bundle, args.check_report, steps)
        return
    version = (base.core_vc.check.LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    if not subprocess.check_output(["lean", "--version"], text=True).startswith(f"Lean (version {version},"):
        raise SystemExit(f"expected Lean {version}")
    with tempfile.TemporaryDirectory(prefix="automatic-direct-") as tmp:
        root = Path(tmp).resolve()
        previous = archive.check(root, bundle, args.jobs)
        info = checked.append(root, bundle, args.jobs, previous)
        for step in steps:
            info = step.append(root, bundle, args.jobs, info)
    if args.report:
        with args.report.open("xb") as f:
            f.write(encode(info))
    print("Checked four scalar tables with inferred mode, rank and replay plans.")


if __name__ == "__main__":
    main()
