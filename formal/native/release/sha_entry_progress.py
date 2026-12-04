"""Prove complete release SHA callers with a CBZ-guarded ingestion phase."""

import argparse
from graphlib import TopologicalSorter
import json
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import linkage, signed, words
from macho import Image, require
from norito import sha, write_json
from release.control_bounds import lean_module, successors

ENTRIES = {"sha2::update", "sha512::update", "sha2::digest", "sha2::digest224", "sha256::schema_hash"}


def array(values):
    return "#[" + ",".join(map(str, values)) + "]"


def entry_module(image, pc, raw, row, env, imports, probes, finalizer):
    code = words(raw)
    first = row["byte_phase_entry_pc"]
    start = first - 8  # SUBS and B.EQ precede the first actual byte.
    leave = row["exit_pc"]
    bl = row["compressor_pc"]
    counter = row["counter_register"]
    header, = [p for p in range(start-24, start, 4)
               if (w := code[(p-pc)//4]) >> 24 == 0xb4 and p+4*signed((w>>5)%2**19,19) == leave]
    zero_words = 1
    tested = code[(header-pc)//4] % 32
    copied = (code[(start-pc)//4-2] >> 16) % 32
    if tested != copied:
        saved = 0xaa0003e0 | (tested << 16) | copied
        first_copy, = [p for p in range(pc, header, 4) if code[(p-pc)//4] == saved]
        zero_words += (header-first_copy)//4
        header = first_copy
    head_len = (start-header)//4
    finish = pc+len(raw)
    index = (bl-start)//4
    compressor = "Compressor" + row["callee_name"].split("::")[0].capitalize()
    compcost = row["callee_instructions"]
    finalpc = finalizer["pc"]
    finalcost = finalizer["complete_instruction_bound"]
    # The caller may enter this header with any 64-bit count. Reaching it
    # already includes the cost of any source-specific preparation.
    maximum = head_len + (13*((1 << 64)-1)+11)*(compcost+1)
    edges = {}
    for i,w in enumerate(code):
        p = pc+4*i
        if header < p < leave:
            continue
        if p == header:
            edges[p] = "bytes", (leave,)
            continue
        kind, dests = successors(p, w, imports, probes, image.starts, None)
        if kind == "call":
            require(dests[0] == finalpc, "uncertified call outside the SHA byte phase")
            dests = dests[1:]
        edges[p] = kind, dests
    require(all(t in edges for _,ts in edges.values() for t in ts), "side entry into SHA byte phase")
    lines = [f"namespace E{pc}",
        f"def raw : Array Nat := {array(code)}",
        f"def header := (raw.extract {(header-pc)//4} {(start-pc)//4}).toList",
        f"theorem samePhase : (raw.extract {(start-pc)//4} {(leave-pc)//4}).toList = raw{start} := by decide +kernel",
        f"theorem bindsHeader : setup {header} {first} {leave} {counter} header = some {head_len} := by decide +kernel",
        f"example : setup {header} {first} {leave} {counter} (header.set 0 {code[(header-pc)//4] ^ (1 << 24)}) = none := by decide +kernel",
        f"theorem bindsCounter : lift {start} {counter} {row['compressor']} raw{start} = some down := by decide +kernel",
        f"theorem bindsCompressor : {compressor}.machineWords = {words(image._function_bytes(row['compressor']))} := by decide +kernel",
        "def atPC (p : Nat) : Option Norito.Release.ShaEntry.Event := do",
        f"  guard ({pc} ≤ p && p < {finish} && (p-{pc})%4 == 0)",
        f"  if p = {header} then return .bytes {leave}",
        f"  guard (!(p > {header} && p < {leave}))",
        f"  let w ← raw[(p-{pc})/4]?",
        f"  return .op (← Norito.Release.Bounds.decode {env} false {pc} {finish} p w)",
        "def phase (budget : Nat) : Prop :=",
        f"  setup {header} {first} {leave} {counter} header = some {head_len} ∧",
        f"  (raw.extract {(start-pc)//4} {(leave-pc)//4}).toList = raw{start} ∧",
        f"  lift {start} {counter} {row['compressor']} raw{start} = some down ∧",
        f"  {compressor}.machineWords = {words(image._function_bytes(row['compressor']))} ∧",
        f"  ∀ n : Nat, n < W → ∀ z : Bool, if n = 0 then {zero_words} ≤ budget else",
        f"    ∃ k, {head_len}+k ≤ budget ∧",
        f"      Norito.Native.StreamBounds.Finishes down {index} {compressor}.machine k ⟨2,n,z⟩",
        f"theorem phaseBound : phase {maximum} := by",
        f"  refine ⟨bindsHeader, samePhase, bindsCounter, bindsCompressor, ?_⟩",
        "  intro n fits z; split",
        "  · decide",
        f"  · refine ⟨(13*n+11)*{compcost+1}, ?_, complete{start} n z (by omega) fits down lifted{start}⟩",
        "    simp [W] at fits; omega",
        "abbrev Done := Norito.Release.ShaEntry.Finishes atPC IsFinalizer phase"]
    bounds = {}
    for p in TopologicalSorter({p:ts for p,(_,ts) in edges.items()}).static_order():
        kind, targets = edges[p]
        own_cost = maximum if kind == "bytes" else 1 + (finalcost if kind == "call" else 0)
        bound = own_cost + max((bounds[t] for t in targets), default=0)
        bounds[p] = bound
        ctor = {"return":"ret","stop":"stop","next":"go"}.get(kind, kind)
        args = ["(by decide +kernel)"]
        if kind == "call":
            args.append("finalizerBound")
        if kind == "bytes":
            args.append("phaseBound")
        for dest in targets:
            args += [f"p{dest}", "(by decide +kernel)"]
        lines += [f"theorem p{p} : Done {p} {bound} := .{ctor} " + " ".join(args)]
    lines += [f"theorem entryFinishes : Done {pc} {bounds[pc]} := p{pc}", f"end E{pc}"]
    return lines, {"pc":pc, "inclusive_u64_instruction_bound":bounds[pc], "guard":header,
                   "phase_exit":leave, "compressor_call":bl, "header_words":head_len,
                   "nonempty_phase_bound":f"{head_len}+(13*n+11)*{compcost+1}",
                   "nonphase_instruction_bound":bounds[pc]-maximum}


def prove(image, core, out, streams, finalizer):
    out = out.resolve()
    digest = sha(image.data)
    require(streams["image_sha256"] == finalizer["image_sha256"] == digest, "mixed SHA images")
    require(sha((out/"ShaStreamCost.lean").read_bytes()) == streams["proof_sha256"] and
            sha((out/"FinalizeProgress.lean").read_bytes()) == finalizer["proof_sha256"], "wrong imported SHA proofs")
    entries = {"::".join(core["fns"][i]["name"][k] for k in ("module","name")): row
               for i,row in image.core_entries(core).items()}
    imports, probes = linkage(image)
    finalpc = finalizer["pc"]
    finalcost = finalizer["complete_instruction_bound"]
    stops = [t for t, name in imports.items() if name in ("_exit", "___stack_chk_fail")]
    env = ",".join(array(sorted(v)) for v in ([finalpc], imports, stops, probes))
    lines = ["import ShaStreamCost", "import FinalizeProgress", (HERE/"ShaEntryProgress.lean.inc").read_text(),
             "open Norito.Native.Flow Norito.Native.ShaStream Norito.Release.ShaEntry",
             "namespace CompleteShaEntries", "set_option maxRecDepth 16000", "set_option maxHeartbeats 0",
             f"def env : Env := ⟨{env}⟩",
             f"def IsFinalizer (pc cost : Nat) := pc = {finalpc} ∧ cost = {finalcost} ∧",
             f"  FinalizeProgress.raw = {array(words(image._function_bytes(finalpc)))} ∧",
             f"  FinalizeProgress.Done {finalpc} {finalcost}",
             f"theorem finalizerBound : IsFinalizer {finalpc} {finalcost} :=",
             "  ⟨rfl,rfl,by decide +kernel,FinalizeProgress.finalizeFinishes⟩"]
    expected = ENTRIES | ({"sha512::update_prefix"} & entries.keys())
    reports = {}
    for row in streams["sites"]:
        name = row["caller"]
        if name not in expected:
            continue
        require(name not in reports and row["mode"] == "countdown", "unexpected SHA phases")
        extra, reports[name] = entry_module(image, *entries[name], row, "env", imports, probes, finalizer)
        lines.extend(extra)
    require(reports.keys() == expected, "missing complete SHA entry")
    source = "\n".join(lines+["end CompleteShaEntries"])+"\n"
    lean_module(out, "ShaEntryProgress", source)
    report = {"image_sha256":digest, "entries":reports, "proof_sha256":sha(source.encode()),
              "domain":"valid state, data, output and private stack; normal ARM64 and specified Darwin calls",
              "scope":"complete entry to RET or specified terminal failure; n is the byte count at the header"}
    write_json(out/"sha-entry-progress.json",report)
    return report


def prove_sha512_digest(image, core, out, stream_dir, sha_entry_dir, final_dir, domain_dir):
    from release.acyclic_progress import compile_module

    out = out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    streams = json.loads((stream_dir / "stream-bounds.json").read_bytes())
    final = json.loads((final_dir / "sha512-final-progress.json").read_bytes())
    domains = json.loads((domain_dir / "domains.json").read_bytes())
    require(all(report["image_sha256"] == sha(image.data) for report in (streams, final, domains)),
            "mixed SHA-512 digest evidence")
    require(sha((final_dir / "Sha512FinalProgress.lean").read_bytes()) == final["proof_sha256"]
            and sha((stream_dir / "ShaStreamCost.lean").read_bytes()) == streams["proof_sha256"],
            "wrong SHA-512 dependencies")
    name = "sha512::digest"
    fid, = [i for i, f in enumerate(core["fns"]) if f["name"] == {"module":"sha512","name":"digest"}]
    start, raw = image.core_entries(core)[fid]
    row, = [r for r in streams["sites"] if r["caller"] == name]
    call, = [r for r in domains["sites"] if r["caller"] == name and r["callee"] == final["entry"]]
    require(call["target"] == final["pc"] and {v["tag"] for v in call["domains"]} == set(range(4))
            and all(any(v["tag"] == tag and v["output_capacity"] == "cap" for v in call["domains"])
                    for tag in range(4)), "incomplete SHA-512 finalizer argument domain")
    imports, probes = linkage(image)
    stops = [t for t, symbol in imports.items() if symbol in ("_exit", "___stack_chk_fail")]
    env = ",".join(array(sorted(v)) for v in ([final["pc"]], imports, stops, probes))
    cost = final["complete_instruction_bound"]
    lines = ["import ShaEntryProgress", "import Sha512FinalProgress",
             "open Norito.Native.Flow Norito.Native.ShaStream Norito.Release.ShaEntry",
             "namespace CompleteSha512Digest", "set_option maxRecDepth 16000", "set_option maxHeartbeats 0",
             f"def env : Env := ⟨{env}⟩",
             f"def IsFinalizer (pc cost : Nat) : Prop := pc = {final['pc']} ∧",
             f"  Sha512FinalProgress.raw = {array(words(image._function_bytes(final['pc'])))} ∧",
             "  ∀ (tag : Fin 4) (capacity consumed : BitVec 64) (stable : Bool),",
             "    ∃ r, Sha512FinalProgress.Runs Sha512FinalProgress.machine",
             "      (Sha512FinalProgress.classify tag capacity consumed stable) Sha512FinalProgress.initial r ∧ r.cost ≤ cost",
             f"theorem finalizerBound : IsFinalizer {final['pc']} {cost} := by",
             "  refine ⟨rfl, by decide +kernel, ?_⟩; intro tag cap consumed stable",
             "  obtain ⟨r, path, time, _, _⟩ := Sha512FinalProgress.nativeFinishes tag cap consumed stable",
             "  exact ⟨r,path,time⟩"]
    extra, detail = entry_module(image,start,raw,row,"env",imports,probes,final)
    source = "\n".join(lines + extra + ["end CompleteSha512Digest",
                                      f"#print axioms CompleteSha512Digest.E{start}.entryFinishes", ""])
    compile_module(out, "Sha512DigestProgress", source, [out,final_dir,sha_entry_dir,stream_dir,final_dir/"control"])
    detail["typed_finalizer_call"] = call["pc"]
    result = {"entries":{name:detail}, "image_sha256":sha(image.data), "proof_sha256":sha(source.encode()),
              "callee_domains_sha256":sha((domain_dir/"domains.json").read_bytes())}
    write_json(out/"sha512-digest-progress.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image","core","stream_proofs","finalizer_proofs","out"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    for folder in (args.stream_proofs, args.finalizer_proofs):
        for path in folder.iterdir():
            if path.suffix in (".lean",".olean"):
                dest = args.out/path.name
                if dest.exists():
                    require(path.read_bytes() == dest.read_bytes(), f"conflicting SHA module {path.name}")
                else:
                    shutil.copyfile(path,dest)
    streams = json.loads((args.stream_proofs/"stream-bounds.json").read_bytes())
    finalizer = json.loads((args.finalizer_proofs/"finalize-progress.json").read_bytes())
    result = prove(Image(args.image), json.loads(args.core.read_bytes()), args.out, streams, finalizer)
    print("Whole SHA entries:", len(result["entries"]))
