"""Prove the stack loans supplied to every linked SHA compression entry."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN, annotate, lean_lookup, linkage, literal, signed, words
from macho import Image, require
from norito import sha, write_json


def common_module(out):
    text = "import Flow\n" + (HERE / "compose_sha.lean.inc").read_text()
    (out / "ShaLoans.lean").write_text(text)
    env = dict(os.environ, LEAN_PATH=str(out))

    def compile_module(module, path):
        subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-R", path.parent,
                        "-o", out / (module + ".olean"), path], cwd=PIN, env=env, check=True)
        subprocess.run(["leanchecker", module], cwd=PIN, env=env, check=True)

    compile_module("Flow", HERE.parent / "Flow.lean")
    compile_module("ShaLoans", out / "ShaLoans.lean")
    return compile_module


def compressors(image, core):
    result = {}
    for fid, (start, _) in image.core_entries(core).items():
        fn = core["fns"][fid]
        mod, name = fn["name"]["module"], fn["name"]["name"]
        if mod not in ("sha2", "sha512") or name != "compress":
            continue
        bits = 32 if mod == "sha2" else 64
        state, block = (local["ty"] for local in fn["locals"][:2])
        require(not fn["requires"] and not fn["effects"] and fn["ret"] == "Unit"
                and fn["params"] == [{"local": 0, "mode": "RefMut"}, {"local": 1, "mode": "Ref"}]
                and state == {"Array": [{"Int": f"U{bits}"}, 8]}
                and block == {"Array": [{"Int": "U8"}, 2*bits]}, "changed SHA compressor domain")
        result[start] = (mod, bits)
    require(len(result) == 2, "expected both SHA compressors")
    return result


def offset(w, depth, fp):
    base = {31: -depth, 29: fp}[(w >> 5) & 31]
    distance = (w >> 10) & 4095
    return base - distance if w & (1 << 30) else base + distance


def prove_caller(start, code, depths, calls, by_addr, constants, targets, out, compile_module):
    setup, = [i for i, w in enumerate(code) if w & 0xffc003ff == 0x910003fd]
    restore, = [i for i, w in enumerate(code) if w & 0xffc07fff == 0xa9407bfd]
    fp_offset = ((code[setup] >> 10) & 4095) - depths[setup]
    points = [(start + 4*i, d) for i, d in enumerate(depths) if i == 0 or depths[i-1] != d]
    pcs = [start + 4*i for i, _ in calls]
    stem = f"ShaLoansAt{start}"
    lines = [
        "import ShaLoans", "open Norito.Native.Flow Norito.Native.ShaLoans",
        "set_option maxRecDepth 524288", "set_option maxHeartbeats 0",
        constants,
        f"def start := {start}",
        f"def code : Array Nat := {literal(code)}",
        f"def depth (p : Nat) : Nat := {lean_lookup(points)}",
        f"def fp (pc : Nat) : Option Int := if {start+4*setup} < pc && pc ≤ {start+4*restore} "
        f"then some ({fp_offset}) else none",
        "def f : Routine := ⟨start, start+4*code.size,",
        "  (List.range code.size).map (fun i => (start+4*i,code[i]!)),depth⟩",
        f"def sites : List Nat := {pcs}",
        "theorem frameInvariant : check env f = true := by decide +kernel",
        "theorem initialFrame : fp f.start = none := by decide +kernel",
        "theorem allEdges : f.code.all (edgeOK env f fp sites) = true := by decide +kernel",
        "def atPC (pc : Nat) := code[(pc-start)/4]!",
        "def args (pc dest : Nat) := arguments pc (atPC (pc-8)) (atPC (pc-4)) (atPC pc) (depth pc) dest (fp pc)",
    ]
    rows = []
    controls = []
    for i, target in calls:
        mod, size = targets[target]
        pc = start+4*i
        st, block = [offset(w, depths[i], fp_offset) for w in code[i-2:i]]
        lines += [
            f"theorem straight{pc} : depth ({pc}-8) = depth {pc} ∧ depth ({pc}-4) = depth {pc} ∧",
            f"    fp ({pc}-8) = fp {pc} ∧ fp ({pc}-4) = fp {pc} := by decide +kernel",
            f"theorem decode{pc} : args {pc} {target} = some ({st},{block}) := by decide +kernel",
            f"theorem within{pc} : valid (depth {pc}) ({st}) ({block}) {size} {size*2} := by",
            "  unfold valid; decide +kernel",
            f"theorem composed{pc} (top x29 : Int) (d : Nat) (r : Reach env f ⟨{pc},d⟩ x29)",
            "    (stack : 0 ≤ top - d ∧ top < 2^64) (align : top % 16 = 0) :",
            f"    ∃ s b, arguments {pc} (atPC ({pc}-8)) (atPC ({pc}-4)) (atPC {pc}) d {target} (some x29) = some (s,b) ∧",
            f"      0 ≤ top+s ∧ top+s+{size} ≤ top ∧ 0 ≤ top+b ∧ top+b+{2*size} ≤ top ∧",
            f"      top+s+{size} < 2^64 ∧ top+b+{2*size} < 2^64 ∧",
            f"      (top+s+{size} ≤ top+b ∨ top+b+{2*size} ≤ top+s) ∧ (top+s) % 8 = 0 := by",
            "  have hd := depth_invariant frameInvariant r",
            f"  have hf : x29 = ({fp_offset} : Int) := fp_invariant frameInvariant initialFrame allEdges r _ (by change fp {pc} = some ({fp_offset} : Int); decide +kernel)",
            "  rw [← hd] at stack ⊢",
            "  rw [hf]",
            f"  exact ⟨_, _, decode{pc}, loans within{pc} stack align⟩",
        ]
        rows.append({"caller": by_addr[start], "callee": f"{mod}::compress", "pc": pc,
                     "target": target, "caller_stack_bytes": depths[i], "state_offset_from_entry_sp": st,
                     "block_offset_from_entry_sp": block, "state_bytes": size, "block_bytes": 2*size})
    # Each alteration changes a word consumed by the same decoder or CFG predicate.
    if by_addr[start] == "sha2::update":
        i, target = calls[0]
        pc = start + 4*i
        zero, one, bl = code[i-2:i+1]
        for name, second, branch in [
            ("alias", zero | 1, bl),
            ("outside", 0x913fffe1, bl),
            ("callee", one, bl ^ 1),
        ]:
            lines += [
                f"def bad_{name} := arguments {pc} {zero} {second} {branch} (depth {pc}) {target} (fp {pc})",
                f"theorem rejects_{name} : bad_{name}.any (fun (s,b) => decide (valid (depth {pc}) s b 32 64)) = false := by decide +kernel",
            ]
            controls.append(name)
        # A branch from the instruction before the two setup words jumps over
        # the X0 initialization. Stack depth is still valid on this forged edge.
        lines.extend([
            f"theorem rejects_skip : edgeOK env f fp sites ({pc-12},0x14000002) = false := by decide +kernel",
            f"theorem rejects_fp_clobber : edgeOK env f fp sites ({pc-8},0xaa0003fd) = false := by decide +kernel",
        ])
        controls += ["skip", "fp_clobber"]
    path = out / (stem + ".lean")
    path.write_text("\n".join(lines) + "\n")
    compile_module(stem, path)
    return rows, controls


def inventory(image, targets, rows, compile_module, out):
    """Independently recompute the site's membership from every linked instruction."""
    first, second = sorted(targets)
    actual = {row["pc"]: row["target"] for row in rows}
    require(len(actual) == len(rows), "duplicate SHA call site")
    source = ["import ShaLoans", "open Norito.Native.ShaLoans", "set_option maxRecDepth 16384"]
    count = 0
    for lo in image.starts:
        code = words(image._function_bytes(lo))
        hi = lo + 4*len(code)
        for i in range(0, len(code), 24):
            chunk = code[i:i+24]
            pc = lo + i*4
            packed = sum(w << (j*32) for j,w in enumerate(chunk))
            edges = ",".join(f"({p},{actual[p]})" for p in range(pc, pc+4*len(chunk), 4) if p in actual)
            source.append(f"theorem incomingAt{pc} : incoming {lo} {hi} {pc} {first} {second} 0x{packed:x} "
                          f"{len(chunk)} = [{edges}] := by decide +kernel")
        count += len(code)
    require(count*4 == image.text.size, "incomplete linked text coverage")
    filename = out / "ShaLoanInventory.lean"
    filename.write_text("\n".join(source) + "\n")
    compile_module("ShaLoanInventory", filename)
    return count


def run(image, core, out):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    compile_module = common_module(out)
    entries = image.core_entries(core)
    by_addr = {address: "::".join(core["fns"][i]["name"][k] for k in ("module", "name"))
               for i, (address, _) in entries.items()}
    targets = compressors(image, core)
    imports, probes = linkage(image)
    nonreturn = sorted(addr for addr, name in imports.items() if name in ("___stack_chk_fail", "_exit"))
    constants = (f"def env : Env := ⟨{literal(image.starts)},{literal(sorted(imports))},"
                 f"{literal(nonreturn)},{literal(sorted(probes))}⟩")
    rows = []
    controls = []
    for start in image.starts:
        code = words(image._function_bytes(start))
        calls = []
        for i, w in enumerate(code):
            if w & 0x7c000000 != 0x14000000:
                continue
            dst = start + 4*(i + signed(w % 2**26, 26))
            if dst in targets and (w >> 31 or not start <= dst < start+4*len(code)):
                require(w >> 31 and i >= 2, "unsupported compressor entry edge")
                calls.append((i, dst))
        if calls:
            depths, _ = annotate(start, code, set(image.starts), imports, probes)
            require(all(d is not None for d in depths), "unreachable SHA caller instruction")
            group, mutations = prove_caller(start, code, depths, calls, by_addr, constants, targets,
                                           out, compile_module)
            rows += group
            controls += mutations
    require({row["target"] for row in rows} == set(targets) and len(controls) == 5, "missing SHA evidence")
    scanned = inventory(image, targets, rows, compile_module, out)
    result = {"image_sha256": sha(image.data), "sites": rows, "mutation_controls": controls,
              "linked_instructions_checked_for_incoming_calls": scanned,
              "domain": "valid, aligned Darwin private stack and returning callees preserving X29",
              "property": "state and block addresses form aligned, bounded, nonoverlapping ranges in the caller frame",
              "sorted_core_json_sha256": sha(json.dumps(core, sort_keys=True, separators=(",", ":")).encode()),
              "lean_sha256": {p.name: sha(p.read_bytes()) for p in sorted(out.glob("*.lean"))}}
    write_json(out / "composition.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image", "core", "out"):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    report = run(Image(args.image), json.loads(args.core.read_bytes()), args.out)
    print(f"Checked {len(report['sites'])} SHA compressor calls")
