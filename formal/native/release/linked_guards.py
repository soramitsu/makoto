"""Connect linked epilogue fetches and protected body observations to the call-stack proof."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN
from macho import require
from norito import sha, write_json
from release.acyclic_progress import compile_module


def run(flow, guards, control, out):
    flow, guards, control, out = (p.resolve() for p in (flow, guards, control, out))
    out.mkdir(parents=True, exist_ok=True)
    report = json.loads((flow / "failure-flow.json").read_bytes())
    require(sha((flow / "FailureExcluded.lean").read_bytes()) == report["proof_sha256"],
            "changed whole-image proof")
    normal = (guards / "normal/normal-guards.json").read_bytes()
    require(sha(normal) == report["guard_contracts_sha256"], "changed protected body proofs")
    reload = guards / "reload"
    rows = json.loads((reload / "reload.json").read_bytes())
    require(rows["image_sha256"] == report["image_sha256"], "different epilogue image")
    path = [out, flow, control, reload, PIN / ".lake/build/lib/lean"]
    compile_module(out, "GuardFetch", (HERE / "linked_guards.lean.inc").read_text(), path)
    src = ["import GuardFetch", "import Lean",
           "open Norito.Release.FailureImage Norito.Native.Flow Norito.Release.Guards Norito.Release.FailureFlow Norito.Release.LinkedGuards",
           "namespace Norito.Release.LinkedImage", "set_option maxRecDepth 65536", "set_option maxHeartbeats 12000000"]
    by_name = {r["name"]: r for r in json.loads(normal)["entries"]}
    for i, row in enumerate(rows["entries"]):
        pc = by_name[row["name"]]["check"]
        src.extend([f"theorem fetch{i} : readWords imageCode {pc} 6 = some gate{i}.words := by decide +kernel",
                    f"theorem matched{i} {{slide : W}} {{s : State}} (h : AfterBody gate{i} slide s) :",
                    f"    Matches model.slot gate{i} slide s := by",
                    "  obtain ⟨ops, ds, dst, _⟩ := h",
                    f"  obtain ⟨ops2, ds2, effect, _⟩ := guard{i}Effect slide s",
                    f"  change decodeAll {pc} guard{i} = some ops at ds",
                    "  rw [ds] at ds2", "  cases ds2", "  split at effect",
                    "  next equal => exact equal.symm",
                    f"  next => change (execute slide ops {pc} s).1 = {pc+24} at dst; omega"])
    count = len(rows["entries"])
    src.extend(["theorem locations : Located model imageCode := by", "  intro pc g gate",
                "  change gates.find? (fun k => k.pc == pc) = some g at gate",
                "  have test : (g.pc == pc) = true := List.find?_some (p := fun k : Gate => k.pc == pc) gate",
                "  have site : g.pc = pc := beq_iff_eq.mp test",
                "  have mem := List.mem_of_find?_eq_some gate", "  subst pc",
                "  simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at mem",
                "  rcases mem with " + " | ".join(["rfl"] * count),
                *[f"  · exact ⟨rfl,fetch{i},fun _ _ h => matched{i} h⟩" for i in range(count)],
                "theorem protectedNoFailure (entry : Nat) (initial : entry ∈ starts) (fatal : pc ∈ fatalSites) :",
                "    ¬ RealRun model imageCode [entry] (pc::rest) := fun run =>",
                "  neverAtFailure entry initial fatal (runInModel locations run)",
                "open Lean in", "run_cmd do",
                "  for ax in ← collectAxioms ``protectedNoFailure do",
                '    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"'])
    src.append("end Norito.Release.LinkedImage")
    theorem = compile_module(out, "ProtectedNoFailure", "\n".join(src)+"\n", path)
    result = dict(image_sha256=report["image_sha256"], proof_sha256=theorem,
                  flow_sha256=report["proof_sha256"], entries=report["entries"], guarded_entries=count,
                  guard_words=6*count, guard_contracts_sha256=report["guard_contracts_sha256"],
                  domain="normal AArch64 control and Darwin ABI calls; protected bodies meet their linked return and memory observations")
    write_json(out/"linked-guards.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("flow", "guards", "control", "out"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    print(run(args.flow, args.guards, args.control, args.out))
