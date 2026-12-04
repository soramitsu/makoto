"""Identify the actual nonreturning calls covered by whole-image saved-guard proofs."""

from flow import PIN, words
from macho import require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.core_equivalence import encoded

FAMILIES = {"body", "reload", "normal", "flow", "linked", "typed"}


def _module(folder, name, checksum):
    path = folder / (name + ".lean")
    require(sha(path.read_bytes()) == checksum and path.with_suffix(".olean").is_file(),
            f"changed or missing guard proof {name}")


def check_rows(image, core, guards, names, failure_imports, reports, folders, normal_sha):
    body, reload, normal, flow, linked, typed = (reports[k] for k in ("body", "reload", "normal", "flow", "linked", "typed"))
    require(all(r["image_sha256"] == sha(image.data) for r in reports.values()), "mixed protected guard images")
    require(body["sorted_core_json_sha256"] == sha(encoded(core)), "protected bodies use a different Core")
    require(flow["guard_contracts_sha256"] == linked["guard_contracts_sha256"] == normal_sha
            and linked["flow_sha256"] == typed["whole_image_proof_sha256"] == flow["proof_sha256"]
            and typed["linked_guard_proof_sha256"] == linked["proof_sha256"], "disjoint protected guard proofs")
    _module(folders["body"], "PackageGuardBodies", body["source_sha256"])
    _module(folders["reload"], "GuardReload", reload["source_sha256"])
    _module(folders["flow"], "FailureExcluded", flow["proof_sha256"])
    _module(folders["linked"], "ProtectedNoFailure", linked["proof_sha256"])
    require(flow["entries"] == linked["entries"] == len(image.starts)
            and flow["failure_stub"] == guards["failure_stub"], "changed failure target or entry set")
    sites = guards["sites"]
    expected = {names[g["start"]] for g in sites}
    require(len(expected) == len(sites) == flow["guarded_entries"] == linked["guarded_entries"]
            and linked["guard_words"] == 6 * len(sites), "incomplete guarded-entry set")
    by_family = {}
    for name in ("body", "reload", "normal"):
        entries = reports[name]["entries"]
        rows = {r["name"]:r for r in entries}
        require(rows.keys() == expected and len(entries) == len(expected), f"incomplete {name} guarded-entry set")
        by_family[name] = rows
    require(typed["entries"].keys() == expected, "incomplete typed guarded-entry set")
    gate_indices = {r["name"]:i for i, r in enumerate(reload["entries"])}
    result = []
    for g in sites:
        start, check, failure = (g[k] for k in ("start", "checkAt", "failure"))
        name = names[start]
        b, r, n = (by_family[k][name] for k in ("body", "reload", "normal"))
        t = typed["entries"][name]
        require(b["start"] == r["start"] == start and b["save"] == g["save"] and r["save"] == g["save"] + 12
                and b["failure"] == r["fail"] == failure and g["branch"] == check + 20
                and b["check"] == n["check"] == t["check"] == check and b["claims"]
                and r["reload"] == check + (12 if g["reversed_loads"] else 0)
                and r["next_pc"] == n["next_pc"] == check + 24 and n["guard"] == g["fp_offset"] - g["frameDepth"],
                f"guard body, reload, normal branch or failure PC differs for {name}")
        require(t["admitted_variants"] == len(n["theorems"]) > 0, "missing typed guard variant")
        _module(folders["normal"], n["model"], n["sha256"])
        _module(folders["typed"], "Admitted" + n["model"], t["proof_sha256"])
        call = failure_imports.get(failure)
        require(call and call["caller"] == name and call["target"] == flow["failure_stub"] and call["transfer"] == "BL",
                f"guard failure is not its actual call to ___stack_chk_fail at {failure:#x}")
        result.append(dict(caller=name, start=start, check=check, spill_offset=g["fp_offset"], save_pc=r["save"],
                           branch=g["branch"], normal_pc=n["next_pc"], failure_pc=failure,
                           failure_word=words(image.read(failure, 4))[0], target=call["target"],
                           gate_index=gate_indices[name], body_claims=b["claims"], reload_theorem=r["theorem"],
                           typed_theorems=["admitted_" + label for label in n["theorems"]],
                           typed_proof_sha256=t["proof_sha256"]))
    require({r["failure_pc"] for r in result} == failure_imports.keys() and len(result) == len(failure_imports),
            "protected guards omit or duplicate a nonreturning import PC")
    require(sum(len(r["typed_theorems"]) for r in result) == typed["typed_variants"], "typed guard count differs")
    return sorted(result, key=lambda r:r["gate_index"])


def join(image, core, guards, names, imports, reports, folders, normal_sha, control, out):
    failures = {r["pc"]: r for r in imports if r["callee"] == "___stack_chk_fail"}
    rows = check_rows(image, core, guards, names, failures, reports, folders, normal_sha)
    # Instantiate the imported whole-image theorem with this index's actual entry and BL lists.
    # Both tables and the bytes/decodes at every failure site reduce inside Lean's kernel.
    pcs = [r["failure_pc"] for r in rows]
    words_at = ", ".join(f"({r['failure_pc']}, {r['failure_word']})" for r in rows)
    checks = ", ".join(f"({r['check']}, {r['spill_offset'] % 2**64})" for r in rows)
    source = f"""import ProtectedNoFailure
import Lean
open Norito.Release.FailureImage Norito.Release.FailureFlow Norito.Release.LinkedGuards Norito.Release.LinkedImage
namespace Norito.Release.CallComposition
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
def linkedEntries : List Nat := {sorted(image.starts)}
def linkedFailurePCs : List Nat := {pcs}
def failureWords : List (Nat × Nat) := [{words_at}]
theorem entriesMatch : starts = linkedEntries := by decide +kernel
theorem failuresMatch : fatalSites = linkedFailurePCs := by decide +kernel
theorem epiloguesMatch : gates.map (fun g => (g.pc, g.spill.toNat)) = [{checks}] := by decide +kernel
theorem fatalCalls : failureWords.all (fun w => word w.1 imageCode == some w.2 &&
    decide (Norito.Release.Bounds.decode model.env false 0 0 w.1 w.2 = some .abort)) = true := by decide +kernel
theorem excluded (entry pc : Nat) (rest : List Nat) (initial : entry ∈ linkedEntries) (fatal : pc ∈ linkedFailurePCs) :
    ¬ RealRun model imageCode [entry] (pc::rest) := by
  rw [← entriesMatch] at initial
  rw [← failuresMatch] at fatal
  exact protectedNoFailure entry initial fatal
open Lean in
run_cmd do
  for th in [``excluded, ``epiloguesMatch, ``fatalCalls] do
    for ax in ← collectAxioms th do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected proof dependency {{ax}}"
end Norito.Release.CallComposition
"""
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    deps = [out, folders["linked"], folders["flow"], folders["reload"], control, PIN / ".lake/build/lib/lean"]
    proof = compile_module(out, "GuardFailureCalls", source, deps)
    write_json(out / "failure-sites.json", rows)
    return dict(excluded_import_calls=len(rows), typed_variants=reports["typed"]["typed_variants"],
                guarded_entries=len(rows), proof_sha256=proof, sites_sha256=sha((out / "failure-sites.json").read_bytes()),
                theorem="Norito.Release.CallComposition.excluded",
                domain={"linked": reports["linked"]["domain"], "typed":reports["typed"]["domain"]})
