"""Prove the write footprints of linked SHA compressor calls and both updates preserve caller canaries."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from release import compose_sha, guards
from flow import annotate, linkage, signed, words
from macho import Image, require
from norito import sha, write_json
import sha_compress
import sha_update


def decoded_guard(guard):
    return guard["save"] + 12, guard["checkAt"] + 12 * guard["reversed_loads"]


def call_proof(row, guard):
    pc, dest, state, block, width = (row[k] for k in
        ("pc", "target", "state_offset_from_entry_sp", "block_offset_from_entry_sp", "state_bytes"))
    frame = -guard["frameDepth"]
    slot = frame + guard["fp_offset"]
    store, load = decoded_guard(guard)
    return f"""
theorem guarded{pc} (top x29 : Int) (d : Nat) (r : Reach env f ⟨{pc},d⟩ x29) :
    ∃ state block slot, arguments {pc} (atPC ({pc}-8)) (atPC ({pc}-4)) (atPC {pc}) d {dest} (some x29)
        = some (state,block) ∧
      spill (atPC {store}) (atPC {load}) x29 = some slot ∧
      valid d state block {width} {2*width} ∧
      (0 ≤ top-d ∧ top < 2^64 → 0 ≤ top+slot ∧ top+slot+8 ≤ 2^64) ∧
      ∀ before after, CompressorWrites before after (top-d) (top+state) {width} →
        SameGuard before after (top+slot) := by
  have hd := depth_invariant frameInvariant r
  have hf : x29 = ({frame} : Int) := fp_invariant frameInvariant initialFrame allEdges r _
    (by change fp {pc} = some ({frame} : Int); decide +kernel)
  rw [← hd, hf]
  refine ⟨{state},{block},{slot},decode{pc},?_,within{pc},?_,?_⟩
  · decide +kernel
  · exact frame_address (by decide +kernel)
  · exact loan_preserves (by decide +kernel) (by decide +kernel) top
"""


def overlap_control(row, guard):
    pc, dest, block = (row[k] for k in ("pc", "target", "block_offset_from_entry_sp"))
    slot = guard["fp_offset"] - guard["frameDepth"]
    changed = 0xd1000000 | ((-guard["fp_offset"]) << 10) | (29 << 5)
    # This SUB puts the mutable state at the guard, while preserving the ordinary
    # compressor loan contract and every other instruction in the argument sequence.
    return f"""
theorem overlapping_mutable_state :
    arguments {pc} {changed} (atPC ({pc}-4)) (atPC {pc}) (depth {pc}) {dest} (fp {pc})
      = some ({slot},{block}) ∧ valid (depth {pc}) ({slot}) ({block}) 32 64 ∧
    ∃ before after, CompressorWrites before after (4096-(depth {pc} : Int)) ({4096+slot}) 32 ∧
      ¬ SameGuard before after ({4096+slot}) := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ => 0,
    fun p => if p = {4096+slot} then 1 else 0, ?_, ?_⟩
  · intro p _ outside
    have hp : p ≠ {4096+slot} := by omega
    simp [hp]
  · intro h
    have wrong := h 0 (by decide) (by decide)
    simp at wrong
""", {"pc": pc-8, "replacement_word": changed, "original_call_pc": pc,
       "state_from_entry_sp": slot, "otherwise_valid_state_and_block_loans": True}


def update_proofs(start, code, guard, row):
    cap = 104 if row["state_bytes"] == 32 else 216
    d = row["caller_stack_bytes"]
    slot = guard["fp_offset"] - guard["frameDepth"]
    store, load = decoded_guard(guard)
    index, = [i for i, w in enumerate(code) if w == 0x38296aea]
    setup, = [i for i,w in enumerate(code[:index]) if w & 0xffc003ff == 0x910003f7]
    mov, = [i for i, w in enumerate(code[:index]) if w == 0xaa0003f3]
    mask, base, width = index-2, row["block_offset_from_entry_sp"], row["block_bytes"]
    # update_prefix retains its input pointer in X22; the full-slice updates use X21.
    # Both LDRB instructions advance their own pointer without clobbering the X9 index.
    source_load = 0x384016ca if row["caller"] == "sha512::update_prefix" else 0x384016aa
    require(code[mask] == {64: 0x92401509, 128: 0x92401909}[width]
            and code[index-1] == source_load, "indexed store lost its X9 mask or byte load")
    at = lambda i: start+4*i
    # sha_update.byte_loop checks every loop word and branch, including callee-saved X23.
    # sha_update.execute checks X19 provenance and every non-loop memory instruction.
    source = [f"""
theorem indexedGuard (top : Int) (cursor : BitVec 64) :
    ∃ block width slot,
      indexedBlock (atPC {at(setup)}) (atPC {at(mask)}) (atPC {at(index)}) (depth {at(index)}) =
        some (block,width) ∧ spill (atPC {store}) (atPC {load}) ({-guard['frameDepth']}) = some slot ∧
      ∀ before after, StoreWrites before after (top+block+((cursor &&& BitVec.ofNat 64 (width-1)).toNat : Int)) 1 →
        SameGuard before after (top+slot) := by
  refine ⟨{base},{width},{slot},by decide +kernel,by decide +kernel,?_⟩
  intro before after eff
  have hm : (cursor &&& BitVec.ofNat 64 ({width}-1)).toNat = cursor.toNat % {width} := by
    change (cursor &&& BitVec.ofNat 64 (2^{width.bit_length()-1}-1)).toNat = cursor.toNat % 2^{width.bit_length()-1}
    rw [BitVec.toNat_and]
    simpa using Nat.and_two_pow_sub_one_eq_mod cursor.toNat {width.bit_length()-1}
  rw [hm] at eff
  exact indexed_preserves (by decide +kernel) (by decide +kernel) top cursor before after eff
"""]
    # Enlarge the AND mask by one bit and select the first saved guard byte.
    wider_mask = code[mask] + (1 << 10)
    source.append(f"""
theorem overlapping_indexed_store :
    indexedBlock (atPC {at(setup)}) {wider_mask} (atPC {at(index)}) (depth {at(index)})
      = some ({base},{2*width}) ∧
    let cursor : BitVec 64 := {slot-base}
    ({base} : Int) + ((cursor &&& BitVec.ofNat 64 ({2*width}-1)).toNat : Int) = {slot} ∧
      ∃ before after, StoreWrites before after ({4096+slot}) 1 ∧ ¬SameGuard before after ({4096+slot}) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => 0,
    fun p => if p = {4096+slot} then 1 else 0,?_,?_⟩
  · intro p outside
    have hp : p ≠ {4096+slot} := by omega
    simp [hp]
  · intro h
    have wrong := h 0 (by decide) (by decide)
    simp at wrong
""")
    ctx = []
    for i, w in enumerate(code):
        if w & 0xffc003e0 == 0xad000260:
            off, size = 16*signed(w >> 15 & 127, 7), 32
        elif w & 0xffe00fe0 == 0x3c800260:
            off, size = signed(w >> 12 & 511, 9), 16
        elif w & 0xffc003e0 == 0xf9000260:
            off, size = (w >> 10 & 4095)*8, 8
        else:
            continue
        ctx.append({"pc": at(i), "ctx_offset": off, "size": size})
        source.append(f"""
theorem contextGuard{at(i)} (top ctx : Int) (privateFrame : ctx+{cap} ≤ top-{d} ∨ top ≤ ctx) :
    ∃ off size slot, atPC {at(mov)} = 0xaa0003f3 ∧ contextRange (atPC {at(i)}) = some (off,size) ∧
      spill (atPC {store}) (atPC {load}) ({-guard['frameDepth']}) = some slot ∧
      ∀ before after, StoreWrites before after (ctx+off) size → SameGuard before after (top+slot) := by
  refine ⟨{off},{size},{slot},by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  exact context_preserves (by decide +kernel) (by decide +kernel) privateFrame
""")
    # Audit the full caller word list, not merely the selected store PCs.
    expected = [at(index), *(s["pc"] for s in ctx)]
    source.append(f"""
theorem indirectStoreInventory :
    (f.code.filterMap fun (pc,w) => if indirectStore w then some pc else none) = {sorted(expected)} := by
  decide +kernel
""")
    require(len(ctx) in (4,14), "missing update context stores")
    return source, {"routine": row["caller"], "cursor_store_pc": at(index), "mask_pc": at(mask),
                    "block_setup_pc": at(setup), "block_from_entry_sp": base, "block_bytes": width,
                    "context_register_setup_pc": at(mov), "context_bytes": cap, "context_stores": ctx,
                    "overlap_control": {"pc": at(mask), "original_word": code[mask], "replacement_word": wider_mask,
                                        "cursor": slot-base, "address_from_entry_sp": slot}}


def checked_sites(image, core, out, loans):
    groups = defaultdict(list)
    by_name = {"::".join(core["fns"][i]["name"][k] for k in ("module", "name")): pc
               for i, (pc, _) in image.core_entries(core).items()}
    for row in loans["sites"]:
        groups[by_name[row["caller"]]].append(row)
    imports, probes = linkage(image)
    terminal, = [pc for pc,s in imports.items() if s == "___stack_chk_fail"]
    got, = [pc for pc,s in image.bind_names.items() if s == ("___stack_chk_guard",1,0)]
    guard_model = guards.write_module(out, "GuardModel", ["import Flow", (HERE/"guards.lean.inc").read_text()])
    guards.compile_module(guard_model, out)
    prereq = guards.write_module(out, "GuardShaModel", ["import ShaLoans", "import GuardModel", (HERE/"guard_indirect_sha.lean.inc").read_text()])
    guards.compile_module(prereq,out)
    reports, updates, overlap = [], [], []
    for start, rows in groups.items():
        code = words(image._function_bytes(start))
        depths, _ = annotate(start,code,set(image.starts),imports,probes)
        guard = guards.guard_site(image,start,code,depths,terminal,got)
        require(guard is not None, "SHA caller is missing a decoded guard")
        store, load = decoded_guard(guard)
        source = [f"import ShaLoansAt{start}", "import GuardShaModel",
                  "open Norito.Native.ShaLoans Norito.Release.GuardSha",
                  "set_option maxRecDepth 524288", "set_option maxHeartbeats 0"]
        for row in rows:
            require(store < row["pc"] < load, "compressor call outside guard interval")
            source.append(call_proof(row,guard))
            reports.append({**row, "guard_store_pc": store, "guard_load_pc": load,
                            "guard_offset_from_entry_sp": guard["fp_offset"] - guard["frameDepth"]})
        if rows[0]["caller"] in ("sha2::update","sha512::update","sha512::update_prefix"):
            require(len(rows) == 1, "unexpected compressor calls in SHA update")
            update, report = update_proofs(start,code,guard,rows[0])
            updates.append(report)
            source.extend(update)
        if rows[0]["caller"] == "sha2::update":
            theorem, control = overlap_control(rows[0],guard)
            source.append(theorem)
            overlap.append({**control,"original_word": code[(control["pc"]-start)//4]})
        outpath = guards.write_module(out, f"GuardShaAt{start}", source)
        guards.compile_module(outpath, out)
    expected = {"sha2::update", "sha512::update"} | ({"sha512::update_prefix"} & by_name.keys())
    require({row["routine"] for row in updates} == expected and len(overlap)==1,
            "missing guarded update or overlap check")
    return reports, updates, overlap


def finish(image, core, out, loans):
    """Consume the same image and Core as the kernel-checked incoming-loan inventory."""
    require(loans["image_sha256"] == sha(image.data) and loans["sorted_core_json_sha256"] ==
            sha(json.dumps(core,sort_keys=True,separators=(",",":")).encode()), "SHA loan evidence identity mismatch")
    compressors = sha_compress.run(image,core,out/"compression")
    update_traces = sha_update.run(image,core,out/"updates")
    sites, updates, overlap = checked_sites(image,core,out,loans)
    result = {"image_sha256": sha(image.data), "sites": sites, "updates": updates,
              "compressor_footprint_traces": compressors, "update_traces": update_traces,
              "linked_words_scanned": loans["linked_instructions_checked_for_incoming_calls"],
              "overlap_controls": overlap,
              "assumptions": ["valid aligned private Darwin stacks, writable context disjoint from that stack",
                              "AArch64 instruction models, SHA symbolic memory lifter and Darwin call ABI"],
              "property": "Every compressor's caller-visible mutable state and private stack preserve its caller's eight saved guard bytes. Every indexed block store and context write in either guarded update preserves the guard.",
              "input_hashes": {p.name: sha(p.read_bytes()) for p in (Path(__file__),HERE/"guard_indirect_sha.lean.inc",
                  HERE/"guards.py",HERE/"guards.lean.inc",HERE/"compose_sha.py",HERE/"compose_sha.lean.inc",HERE.parent/"sha_arm.py",
                  HERE.parent/"sha_compress.py",HERE.parent/"sha_update.py")}}
    write_json(out/"sha-guard.json",result)
    return result


def run(image, core, out):
    out = Path(out).resolve()
    out.mkdir(parents=True,exist_ok=True)
    return finish(image, core, out, compose_sha.run(image,core,out))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("image","core","out"):
        parser.add_argument(name,type=Path)
    args = parser.parse_args()
    report = run(Image(args.image),json.loads(args.core.read_bytes()),args.out)
    print(f"Checked {len(report['sites'])} guarded SHA compressor calls and both SHA update routines")
