"""Prove that a finite release call trace on admitted canaries never calls a fatal import."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import annotate, linkage, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.guards import guard_site


def balanced(items, combine):
    if len(items) == 1:
        return items[0]
    mid = len(items) // 2
    return combine(balanced(items[:mid], combine), balanced(items[mid:], combine))


def run(image, out, control, guards):
    out, control, guards = (path.resolve() for path in (out, control, guards))
    out.mkdir(parents=True, exist_ok=True)
    reload = guards / "reload"
    path = [out, control, reload]
    imports, probes = linkage(image)
    require(set(imports.values()) == {"___stack_chk_fail", "_memcpy", "_memmove", "_bzero"},
            "unmodeled release import")
    terminal, = (pc for pc, name in imports.items() if name == "___stack_chk_fail")
    slot, = (pc for pc, sym in image.bind_names.items() if sym == ("___stack_chk_guard", 1, 0))
    digest = sha(image.data)
    normal = json.loads((guards / "normal/normal-guards.json").read_bytes())
    restored = json.loads((reload / "reload.json").read_bytes())
    require(normal["image_sha256"] == restored["image_sha256"] == digest, "canary proof image mismatch")
    names = {r["check"]: r for r in normal["entries"]}
    require(len(names) == len(normal["entries"]), "duplicate canary proof")
    bound_rules = json.loads((control / "bounds.json").read_bytes())
    require(bound_rules["image_sha256"] == digest and
            (control / "ControlBounds.lean").read_bytes() == (HERE / "ControlBounds.lean.inc").read_bytes()
            and (reload / "GuardModel.lean").read_text() == "import Flow\n" + (HERE / "guards.lean.inc").read_text(),
            "wrong control-flow or guard semantics")
    code = words(image.read(image.text.addr, image.text.size))
    base = image.text.addr
    end = base + len(code) * 4
    entries = set(image.starts)
    sites = []
    for pc in image.starts:
        ins = words(image._function_bytes(pc))
        depths, _ = annotate(pc, ins, entries, imports, probes)
        site = guard_site(image, pc, ins, depths, terminal, slot)
        if site:
            sites.append(site)
    require({g["checkAt"] for g in sites} == names.keys(), "missing protected entry")
    blocked = {g["checkAt"] + off for g in sites for off in (4, 8, 12, 16, 20)}
    blocked.update(g["failure"] for g in sites)
    require(not (entries & blocked), "callable entry inside a guard or failure block")

    def array(items):
        return "#[" + ",".join(map(str, sorted(items))) + "]"

    def excludes(items):
        if len(items) == 1:
            return f"pc != {items[0]}"
        mid = len(items) // 2
        return f"(if pc < {items[mid]} then {excludes(items[:mid])} else {excludes(items[mid:])})"

    compile_module(out, "FailureFlow", (HERE / "failure_flow.lean.inc").read_text(), path)
    imports_lean = "namespace Norito.Release.FailureImage\nopen Norito.Release.FailureFlow Norito.Release.Guards Norito.Native.Flow\n"
    options = "set_option maxRecDepth 65536\nset_option maxHeartbeats 12000000\n"
    model = ["import GuardSequences\nimport FailureFlow", imports_lean, options,
             f"def env : Env := ⟨{array(entries)}, {array(imports)}, #[{terminal}], {array(probes)}⟩"]
    facts = []
    for i, site in enumerate(sites):
        pc = site["checkAt"]
        off = site["fp_offset"] % (1 << 64)
        seq = words(image.read(pc, 24))
        name = f"gate{i}"
        row = names[pc]
        require(row["next_pc"] == pc + 24 and row["theorems"] and
                sha((guards / "normal" / (row["model"] + ".lean")).read_bytes()) == row["sha256"],
                "normal branch proof mismatch")
        model.extend([f"def {name} : Gate := ⟨{pc}, {seq}, {off}⟩",
                      f"theorem cert{i} : GateReturns {slot} {name} := by",
                      "  intro slide s valid",
                      f"  change load64 s.mem (s.reg 29 + {off}) = guardValue s.mem (slide + {slot}) at valid",
                      f"  obtain ⟨ops, decoded, dest, _⟩ := guard{i}Effect slide s",
                      "  refine ⟨ops, decoded, ?_⟩",
                      "  simpa only [if_pos valid.symm] using dest"])
        facts.append(name)
    model.extend([f"def gates : List Gate := [{','.join(facts)}]",
                  f"def model : Model := ⟨env, (fun pc => {base} ≤ pc && pc < {end} && pc % 4 == 0 && "
                  f"{excludes(sorted(blocked))}), (fun pc => gates.find? (fun g => g.pc == pc)), {slot}⟩",
                  "theorem validGate (pc : Nat) (g : Gate) (found : model.gate pc = some g) : GateReturns model.slot g := by",
                  "  change gates.find? (fun g => g.pc == pc) = some g at found",
                  "  have member : g ∈ gates := List.mem_of_find?_eq_some found",
                  "  simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at member",
                  "  rcases member with " + " | ".join(["rfl"] * len(facts)),
                  *[f"  · exact cert{i}" for i in range(len(facts))],
                  f"def starts : List Nat := {sorted(entries)}",
                  "theorem startsLive : starts.all model.live = true := by decide +kernel"])
    failures = [g["failure"] for g in sites]
    sample = sites[0]
    first, fail = sample["start"], sample["failure"]
    redirect = 0x14000000 | ((fail - first) // 4 % (1 << 26))
    model.extend([f"def fatalSites : List Nat := {failures}",
                  "theorem deadSites : fatalSites.all (fun pc => !model.live pc) = true := by decide +kernel",
                  f"theorem redirected : Norito.Release.Bounds.decode model.env false 0 0 {first} {redirect} = "
                  f"some (.go {fail}) ∧ wordOK model {first} {redirect} = false := by decide +kernel"])
    model.append("end Norito.Release.FailureImage")
    compile_module(out, "FailureModel", "\n".join(model)+"\n", path)
    # Each word occurs in exactly one block, in file order over the entire text section.
    chunks = []
    for i in range(0, len(code), 64):
        k = len(chunks)
        chunks.append((f"code{k}", f"ok{k}", f"def code{k} : Code := .block {base+i*4} {code[i:i+64]}\n"
                       f"theorem ok{k} : (code{k}).checked model := by\n  unfold code{k} Code.checked\n  decide +kernel\n"))
    def compile_part(index):
        module = f"FailurePart{index}"
        src = "\n".join(x[2] for x in chunks[index:index+8])
        compile_module(out, module, "import FailureModel\n"+imports_lean+options+src+"\nend Norito.Release.FailureImage\n", path)
        return module
    with ThreadPoolExecutor(max_workers=2) as pool:
        modules = list(pool.map(compile_part, range(0, len(chunks), 8)))
    tree = balanced([r[0] for r in chunks], lambda a,b:f"(Code.join {a} {b})")
    proof = balanced([r[1] for r in chunks], lambda a,b:f"⟨{a}, {b}⟩")
    top = [*["import " + m for m in modules], "import Lean", imports_lean, options,
           f"def imageCode : Code := {tree}", f"theorem checked : imageCode.checked model := {proof}",
           "theorem verified : Verified model imageCode.reads := ⟨fun _ _ => imageCode.sound checked, validGate⟩",
           "theorem releaseCannotAbort (entry : Nat) (admitted : entry ∈ starts)",
           "    (run : Runs model imageCode.reads [entry] (pc::rest))",
           "    (fetch : imageCode.reads pc w) (ordinary : model.gate pc = none) :",
           "    Norito.Release.Bounds.decode model.env false 0 0 pc w ≠ some .abort := by",
           "  apply noFailure verified run _ fetch ordinary",
           "  simpa [Live] using List.all_eq_true.mp startsLive entry admitted",
           "theorem neverAtFailure (entry : Nat) (initial : entry ∈ starts) (fatal : pc ∈ fatalSites) :",
           "    ¬ Runs model imageCode.reads [entry] (pc::rest) := by",
           "  intro run",
           "  have live := reachableLive verified run (by simpa [Live] using List.all_eq_true.mp startsLive entry initial) pc (by simp)",
           "  have dead := List.all_eq_true.mp deadSites pc fatal",
           "  simp [live] at dead",
           "open Lean in\nrun_cmd do\n  for th in [``releaseCannotAbort, ``neverAtFailure, ``redirected] do",
           "   for ax in ← collectAxioms th do",
           '    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"']
    top.append("end Norito.Release.FailureImage")
    theorem = compile_module(out, "FailureExcluded", "\n".join(top)+"\n", path)
    result = {"image_sha256": digest, "proof_sha256": theorem, "entries":len(entries),
              "words":len(code), "guarded_entries":len(sites), "failure_stub":terminal,
              "guard_contracts_sha256":sha((guards / "normal/normal-guards.json").read_bytes()),
              "property":"no finite call/return trace from a linked entry calls a nonreturning Darwin import",
              "domain":"normal AArch64 execution, valid return stack and Darwin memory calls, matched process guard and saved spill at every comparison"}
    write_json(out / "failure-flow.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image","out","control","guards"):
        parser.add_argument(key,type=Path)
    args = parser.parse_args()
    print(run(Image(args.image),args.out,args.control,args.guards))
