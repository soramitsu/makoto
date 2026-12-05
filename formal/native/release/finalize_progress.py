"""Count SHA-256 finalization through its linked compression calls and Darwin exits."""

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
from release import fixed_rounds
from release.control_bounds import lean_module, successors


def prove(image, core, out, compressor):
    """The caller supplies the compressor module regenerated for this proof directory."""
    out = out.resolve()
    raw_entries = image.core_entries(core)
    fid, = (i for i, fn in enumerate(core["fns"]) if fn["name"] == {"module": "sha2", "name": "finalize"})
    start, body = raw_entries[fid]
    limit = start + len(body)
    target = compressor["pc"]
    cost = compressor["instructions_including_ret"]
    require(sha(image._function_bytes(target)) == compressor["machine_sha256"], "wrong compressor image")
    require(sha((out / "CompressorSha2.lean").read_bytes()) == compressor["proof_sha256"],
            "compressor proof does not match the linked code")
    imports, probes = linkage(image)
    edges = {}
    targets = {}
    for offset, word in enumerate(words(body)):
        pc = start + 4 * offset
        kind, dests = successors(pc, word, imports, probes, image.starts, None)
        if kind == "call":
            require(dests[0] == target, "unproved finalizer callee")
            dests = dests[1:]
        require(all(start <= d < limit for d in dests), "transfer out of the finalizer")
        edges[pc] = kind, dests
        targets[pc] = dests

    lean_module(out, "Flow", (HERE.parent / "Flow.lean").read_text())
    lean_module(out, "ControlBounds", (HERE / "ControlBounds.lean.inc").read_text())
    lines = ["import ControlBounds", "import CompressorSha2", "open Norito.Release.Bounds",
             "open Norito.Native.Flow", "namespace FinalizeProgress",
             "set_option maxRecDepth 16000", "set_option maxHeartbeats 0",
             (HERE / "FinalizeProgress.lean.inc").read_text()]
    def array(values):
        return "#[" + ",".join(str(x) for x in sorted(values)) + "]"
    stops = [pc for pc, name in imports.items() if name in ("___stack_chk_fail", "_exit")]
    environment = ",".join(array(values) for values in ([target], imports, stops, probes))
    lines += [f"def env : Env := ⟨{environment}⟩", f"def raw : Array Nat := #{words(body)}",
              "def atPC (pc : Nat) : Option Transfer := do",
              f"  guard ({start} ≤ pc && pc < {limit} && (pc-{start})%4 == 0)",
              f"  let w ← raw[(pc-{start})/4]?",
              f"  decode env false {start} {limit} pc w",
              f"abbrev Done := Finishes atPC {target} {cost} CompressorSha2.machine"]
    bounds = {}
    for pc in TopologicalSorter(targets).static_order():
        kind, dst = edges[pc]
        bound = 1 + max((bounds[p] for p in dst), default=0) + (cost if kind == "call" else 0)
        bounds[pc] = bound
        constructor = {"return": "ret", "stop": "stop", "next": "go", "choose": "choose", "call": "call"}[kind]
        proof = ["(by decide +kernel)"]
        if kind == "call":
            proof.append("CompressorSha2.allInputs")
        for successor in dst:
            proof.extend([f"at{successor}", "(by decide +kernel)"])
        lines += [f"theorem at{pc} : Done {pc} {bound} :=",
                  f"  .{constructor} " + " ".join(proof)]
    calls = [p for p, (k, _) in edges.items() if k == "call"]
    require(len(calls) == 2, "missing compressor call")
    lines += [f"theorem finalizeFinishes : Done {start} {bounds[start]} := at{start}",
              f"example : (decode env false {start} {limit} {calls[0]} 0x94000000) = none := by decide +kernel",
              "end FinalizeProgress"]
    source = "\n".join(lines) + "\n"
    lean_module(out, "FinalizeProgress", source)
    record = {"image_sha256":sha(image.data), "entry":"sha2::finalize", "pc":start,
              "complete_instruction_bound":bounds[start], "compressor_calls":calls, "callee":target,
              "callee_instructions":cost, "proof_sha256":sha(source.encode()),
              "domain":"normal instructions on valid state, output and private stack; Darwin bzero returns and stack-check failure terminates"}
    write_json(out / "finalize-progress.json", record)
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image", "core", "out"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    image = Image(args.image)
    core = json.loads(args.core.read_bytes())
    compressor = fixed_rounds.run(image, core, args.out, modules=("sha2",))["entries"]["sha2::compress"]
    print(prove(image, core, args.out, compressor)["complete_instruction_bound"])
