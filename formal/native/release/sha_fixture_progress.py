"""Prove bounded execution of the SHA-224 known answer and schema boundary fixtures."""

import argparse
from graphlib import TopologicalSorter
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import linkage, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module, get_report
from release.compose_sha_final_domains import lean_goal, rows
from release.control_bounds import successors
from release.sha_entry_progress import array

CALLEES = {"sha2::sha224_known_answer":"sha2::digest224",
           "sha256::schema_digest_block_boundaries":"sha256::schema_hash"}


def run(image, core, out, digest_dir, loans_dir):
    out, digest_dir, loans_dir = (p.resolve() for p in (out, digest_dir, loans_dir))
    out.mkdir(parents=True, exist_ok=True)
    fingerprint = sha(image.data)
    digests = get_report(digest_dir, "sha-entry-progress.json", fingerprint)
    domains = get_report(loans_dir, "domains.json", fingerprint)
    require(sha((digest_dir/"ShaEntryProgress.lean").read_bytes()) == digests["proof_sha256"]
            and all(sha((loans_dir/k).read_bytes()) == v for k,v in domains["verification_sources"].items()),
            "SHA proof source changed")
    functions = {"::".join(core["fns"][i]["name"][k] for k in ("module","name")):entry
                 for i,entry in image.core_entries(core).items()}
    records, transfers, _ = rows(image, core)
    imports, probes = linkage(image)
    code = ["import ShaEntryProgress", "import FinalizerDomains", "open Norito.Native.Flow Norito.Release.ShaEntry",
            "namespace ShaFixtureProgress", "set_option maxRecDepth 16384", "set_option maxHeartbeats 0",
            "set_option linter.unusedVariables false"]
    report = {}
    for name, child_name in CALLEES.items():
        base, raw = functions[name]
        pc_child, child_raw = functions[child_name]
        child = digests["entries"][child_name]
        require(child["pc"] == pc_child, "digest proof selects another function")
        cap = child["inclusive_u64_instruction_bound"]
        sites = {pc for pc, (target, caller) in transfers.items() if caller == name and target == pc_child}
        require(sites and len(sites) == (1 if name.startswith("sha2::") else 5), "changed digest fixture calls")
        loans = [(i,r) for i,r in enumerate(records) if r[0] in sites]
        clauses = [lean_goal(r,i,proposition_only=True) for i,r in loans]
        proofs = [f"domains{r[0]}_{i}" for i,r in loans]
        env = ",".join(array(sorted(xs)) for xs in ([pc_child], imports,
                       [p for p,n in imports.items() if n in ("___stack_chk_fail","_exit")], probes))
        child_ns = f"CompleteShaEntries.E{pc_child}"
        code += [f"namespace E{base}", f"def env : Env := ⟨{env}⟩", f"def raw : Array Nat := {array(words(raw))}",
                 "def atPC (p : Nat) : Option Norito.Release.ShaEntry.Event := do",
                 f"  guard ({base} ≤ p && p < {base+len(raw)} && (p-{base})%4 == 0)",
                 f"  return .op (← Norito.Release.Bounds.decode env false {base} {base+len(raw)} p (← raw[(p-{base})/4]?))",
                 "def Loans : Prop := " + " ∧ ".join(f"({clause})" for clause in clauses),
                 "theorem validLoans : Loans := " + (proofs[0] if len(proofs)==1 else "⟨"+",".join(proofs)+"⟩"),
                 f"def Child (p cost : Nat) : Prop := p = {pc_child} ∧ cost = {cap} ∧",
                 f"  {child_ns}.raw = {array(words(child_raw))} ∧ {child_ns}.Done p cost ∧ Loans",
                 f"theorem childBound : Child {pc_child} {cap} :=",
                 f"  ⟨rfl,rfl,by decide +kernel,{child_ns}.entryFinishes,validLoans⟩",
                 "abbrev Done := Finishes atPC Child (fun _ => False)"]
        edges = {}
        called = set()
        for j,w in enumerate(words(raw)):
            pc = base + 4*j
            kind, dest = successors(pc, w, imports, probes, image.starts, None)
            if kind == "call":
                require(pc in sites and dest[0] == pc_child, "unqualified fixture call")
                called.add(pc)
                dest = dest[1:]
            edges[pc] = kind, dest
        require(called == sites and all(t in edges for _,ts in edges.values() for t in ts),
                "changed fixture control or handoffs")
        costs = {}
        for pc in TopologicalSorter({p:ts for p,(_,ts) in edges.items()}).static_order():
            kind, targets = edges[pc]
            costs[pc] = 1 + (cap if kind == "call" else 0) + max((costs[t] for t in targets), default=0)
            ctor = {"return":"ret", "next":"go"}.get(kind, kind)
            args = ["(by decide +kernel)"]
            if kind == "call":
                args.append("childBound")
            for t in targets:
                args += [f"p{t}", "(by decide +kernel)"]
            code.append(f"theorem p{pc} : Done {pc} {costs[pc]} := .{ctor} " + " ".join(args))
        first = min(sites)
        code += [f"theorem entryReturns : Done {base} {costs[base]} := p{base}",
                 f"theorem badCall : Norito.Release.Bounds.decode env false {base} {base+len(raw)} {first} 0x94000000 = none := by decide +kernel",
                 f"end E{base}", f"#print axioms E{base}.entryReturns"]
        report[name] = {"pc":base, "instruction_bound_including_ret":costs[base], "calls":sorted(sites),
                        "callee":child_name}
    source = "\n".join(code + ["end ShaFixtureProgress", ""])
    digest = compile_module(out, "ShaFixtureProgress", source, [out, digest_dir, loans_dir])
    result = {"image_sha256":fingerprint, "entries":report, "proof_sha256":digest,
              "domain":"normal ARM64 and valid private stack, with qualified fixture loans; includes terminal Darwin guard failure"}
    write_json(out/"sha-fixture-progress.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image","core","out","digests","loans"):
        parser.add_argument(key, type=Path)
    a=parser.parse_args()
    print(run(Image(a.image),json.loads(a.core.read_bytes()),a.out,a.digests,a.loans)["entries"])
