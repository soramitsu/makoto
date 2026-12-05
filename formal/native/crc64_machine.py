#!/usr/bin/env python3
"""Check ARM64 CRC64 copy/read strides, merges and Barrett reduction in a linked Norito image."""
import argparse
from dataclasses import dataclass
import hashlib
import json
import os
import shutil
from pathlib import Path
import struct
import subprocess
import tempfile

from macho import Image

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / "formal/lean"
MODULE = "audit.Norito.Crc64Machine"


def signed(n, bits):
    return n - (1 << bits) if n & (1 << (bits - 1)) else n


def branch_target(pc, w):
    if w & 0x7c000000 == 0x14000000:  # B, BL
        return pc + signed(w & 0x3ffffff, 26)
    if w & 0xff000010 == 0x54000000 or w & 0x7e000000 == 0x34000000:  # B.cond, CBZ/NZ
        return pc + signed((w >> 5) & 0x7ffff, 19)
    if w & 0x7e000000 == 0x36000000:  # TBZ/NZ
        return pc + signed((w >> 5) & 0x3fff, 14)
    return None


@dataclass(frozen=True)
class Block:
    copy: bool
    first: int
    end: int
    words: tuple
    init: tuple
    skips: tuple
    merge: tuple
    residual: tuple
    residual_skip: int


def loops(data):
    if len(data) % 4:
        raise ValueError("unaligned function extent")
    words = struct.unpack(f"<{len(data) // 4}I", data)
    blocks = []
    for end, word in enumerate(words):
        if word & 0xff00001f != 0x54000008:  # potential B.HI backedge
            continue
        body = branch_target(end, word)
        if body is None or body < 12 or body >= end:
            continue
        sub = words[body:end]
        # Discovery only. Lean decodes every word including both branch targets.
        if sum((w & 0xbfe0fc00) == 0x0ee0e000 for w in sub) < 28:
            continue
        copy = any((w & 0xffc00000) == 0xad000000 for w in sub)
        first = body - 12
        # SUBS scratch, remaining, #112 starts the 15-register initialization.
        init = next((i for i in reversed(range(first)) if words[i] & 0xfffffc00 == 0xf101c000), None)
        if init is None:
            raise ValueError("CRC64 stride lacks lane initialization")
        skips = [branch_target(i, words[i]) for i in range(init, first)
                 if words[i] & 0xff00001f == 0x54000003]
        if len(skips) != 2 or any(not end < t < len(words) for t in skips):
            raise ValueError("invalid short-input edges")
        for pc, w in enumerate(words):
            target = branch_target(pc, w)
            if target is not None and init < target <= end and (pc, target) != (end, body):
                raise ValueError("unexpected edge into CRC64 machine block")
            if w & 0xfffffc1f in (0xd61f0000, 0xd63f0000):
                raise ValueError("indirect branch in containing CRC64 function")
        merge_start = end + 1
        residual_start = merge_start + 42
        residual_back = next((i for i in range(residual_start + 3, len(words))
                              if branch_target(i, words[i]) == residual_start + 3), None)
        skip = branch_target(residual_start+1, words[residual_start+1])
        if residual_back is None or skip is None or not residual_back < skip < len(words):
            raise ValueError("missing residual stride")
        for pc, w in enumerate(words):
            target = branch_target(pc, w)
            if target is not None and merge_start < target <= residual_back and (pc, target) != (residual_back, residual_start+3):
                raise ValueError("unexpected edge into residual CRC64 stride")
        blocks.append(Block(copy, init, residual_back + 1, tuple(words[first:end+1]),
                            tuple(words[init:first]), tuple(t-init for t in skips),
                            tuple(words[merge_start:residual_start]), tuple(words[residual_start:residual_back+1]),
                            skip-residual_start))
    if len(blocks) != 2 or {b.copy for b in blocks} != {False, True}:
        raise ValueError("expected one read-only and one copying CRC64 stride")
    return blocks


@dataclass(frozen=True)
class FinalRange:
    kind: str
    first: int
    words: tuple


def reductions(code):
    words = struct.unpack(f"<{len(code)//4}I", code)
    found = []
    for i, w in enumerate(words):
        if w == 0xd28c7aa9:
            found.append(FinalRange("base", i, words[i:i+8]))
        elif w == 0xd28be80c:
            found.append(FinalRange("fold", i, words[i:i+4]))
        elif w == 0x4e180421:
            found.append(FinalRange("barrett", i-2, words[i-2:i+10]))
    if sorted(r.kind for r in found) != ["barrett", "barrett", "base", "fold", "fold"]:
        raise ValueError("missing or ambiguous CRC64 final reduction")
    for r in found:
        for pc, w in enumerate(words):
            target = branch_target(pc, w)
            if target is not None and r.first < target < r.first+len(r.words):
                raise ValueError("edge into CRC64 coefficient or final reduction")
    return found


@dataclass(frozen=True)
class Mini:
    copy: bool
    absorb: bool
    count: int
    first: int
    ops: tuple
    ctrl: tuple
    next_guard: int


def residual_groups(code, blocks):
    words = struct.unpack(f"<{len(code)//4}I", code)
    checks = []
    bridges = []
    permitted = set()
    for block in blocks:
        cursor = block.end
        # Either fall through from the eight-lane loop or arrive from the
        # seven-word initializer when the next eight words do not fit.
        merge = branch_target(cursor, words[cursor])
        if merge is None or not cursor < merge < len(words) or block.first+block.skips[1] != cursor+1:
            raise ValueError("missing short-initialization merge")
        bridges.append((block.copy, cursor, words[cursor:merge]))
        permitted.add(cursor+1)
        for count in (4, 2, 1):
            guard = next((i for i in range(merge, min(merge+85, len(words)-1))
                          if words[i+1] & 0xff000010 == 0x54000000), None)
            if guard is None:
                raise ValueError("missing residual group guard")
            target = branch_target(guard+1, words[guard+1])
            if target is None or not guard+2 < target < len(words):
                raise ValueError("residual guard leaves function")
            checks.append(Mini(block.copy,False,count,merge,words[merge:guard],words[guard:guard+2],target-guard))
            absorb = guard+2
            tail_len = 3 if count == 1 or block.copy else (2 if count == 4 else 1)
            tail = target-tail_len
            checks.append(Mini(block.copy,True,count,absorb,words[absorb:tail],words[tail:target],0))
            permitted.update((merge, absorb, guard))
            if count == 1:
                permitted.add(absorb+1)
                if block.first+block.skips[0] != guard:
                    raise ValueError("small-input edge bypasses scalar guard")
            merge = target
        for pc, w in enumerate(words):
            target = branch_target(pc, w)
            if target is not None and cursor < target < merge and target not in permitted:
                raise ValueError("edge into a residual CRC64 block")
    return checks, bridges


def numeral_words(words):
    return "[" + ", ".join(f"0x{w:08x}" for w in words) + "]"


def mutation_checks(words, copy):
    def first(mask, opcode):
        return next(i for i, w in enumerate(words) if (w & mask) == opcode)
    cases = [
        ("coefficient", 3, 1 << 5), ("upper_product", first(0xffe0fc00, 0x4ee0e000), 1 << 30),
        ("lane", first(0xffe0fc00, 0x6e201c00), 1 << 16),
        ("load_offset", first(0xffc00000, 0xad400000), 1 << 15),
        ("remaining", len(words)-3, 1 << 10), ("backedge", len(words)-1, 1 << 5),
        ("unsupported_word", 12, 0xffffffff),
    ]
    if copy:
        cases.append(("store_operand", first(0xffc00000, 0xad000000), 1))
    return [(name, i, words[i] ^ flip) for name, i, flip in cases]


def prove(blocks, finishes, mini, bridges, mutations, proof_dir=None):
    lines = ["import audit.Norito.Crc64Residual", "import audit.Norito.Crc64Schedule", "open Norito.Crc64Machine", "set_option maxRecDepth 8192",
             "set_option maxHeartbeats 4000000"]
    names = []
    for b in blocks:
        label = "copy" if b.copy else "read"
        mode = str(b.copy).lower()
        lines += [f"def {label}Words : List Nat := {numeral_words(b.words)}",
                  f"theorem {label}Block : execute {mode} {label}Words = some (expected {mode}) := by decide +kernel"]
        a, c = b.skips
        lines += [f"def {label}Init : List Nat := {numeral_words(b.init)}",
                  f"theorem {label}Layout : {label}Init = initWords {mode} {a} {c} := by decide +kernel",
                  f"theorem {label}Contract : contract {mode} {label}Words := artifact_contract {label}Block"]
        lines += [f"def {label}MergeWords : List Nat := {numeral_words(b.merge)}",
                  f"theorem {label}Merge : merge8 {mode} {label}MergeWords = some (mergeExpected {mode}) := by decide +kernel",
                  f"def {label}Residual : List Nat := {numeral_words(b.residual)}",
                  f"theorem {label}ResidualBlock : execute8 {mode} {b.residual_skip} {label}Residual"
                  f" = some (expected8 {mode}) := by decide +kernel"]
        names += [label + suffix for suffix in ("Block", "Layout", "Contract", "Merge", "ResidualBlock")]
        if mutations:
            name = label + "_wrong_entry_lane"
            lines += [f"theorem {name} : ({label}Init.set 2 {b.init[2] ^ 1})"
                      f" ≠ initWords {mode} {a} {c} := by decide +kernel"]
            names.append(name)
            lines += [f"theorem {label}_wrong_merge : merge8 {mode} ({label}MergeWords.set 13 {b.merge[13] ^ (1<<5)})"
                      f" ≠ some (mergeExpected {mode}) := by decide +kernel",
                      f"theorem {label}_wrong_residual : execute8 {mode} {b.residual_skip} ({label}Residual.set 0 {b.residual[0] ^ (1<<10)})"
                      f" ≠ some (expected8 {mode}) := by decide +kernel"]
            names.extend([label + "_wrong_merge", label + "_wrong_residual"])
            for key, index, value in mutation_checks(b.words, b.copy):
                name = f"{label}_{key}"
                lines += [f"theorem {name} : execute {mode} ({label}Words.set {index} {value})"
                          f" ≠ some (expected {mode}) := by decide +kernel"]
                names.append(name)
    for copy, addr, bridge in bridges:
        mode = str(copy).lower()
        label = "bridgeCopy" if copy else "bridgeRead"
        lines += [f"theorem {label} : {numeral_words(bridge)} = Residual.skipEarlier {mode} := by decide +kernel"]
        names.append(label)
    for i, m in enumerate(mini):
        label = f"small{i}"
        mode, absorb = str(m.copy).lower(), str(m.absorb).lower()
        src_post = 16 if m.absorb and m.count == 1 else 32 if m.absorb and m.count == 2 and not m.copy else 0
        dst_post = 16 if m.absorb and m.count == 1 and m.copy else 0
        pred = f"Residual.accepts {mode} {absorb} {m.count} {src_post} {dst_post}"
        lines += [f"def {label}Ops : List Nat := {numeral_words(m.ops)}",
                  f"theorem {label}Fold : {pred} {label}Ops = true := by decide +kernel",
                  f"theorem {label}Control : {numeral_words(m.ctrl)} = Residual.ctrl {mode} {absorb}"
                  f" {m.count} {len(m.ops)} {m.next_guard} := by decide +kernel"]
        names.extend([label+"Fold", label+"Control"])
        if mutations:
            idx = next(k for k, w in enumerate(m.ops) if w & 0xffe0fc00 == 0x0ee0e000)
            lines += [f"theorem {label}Changed : {pred} ({label}Ops.set {idx} {m.ops[idx] ^ (1<<5)}) = false := by decide +kernel"]
            names.append(label+"Changed")
    for i, r in enumerate(finishes):
        name = f"finish{i}"
        output = r.words[-1] & 31
        if r.kind == "barrett" and output not in (0, 8):
            raise ValueError("unexpected CRC64 result register")
        template = {"base": "finalBaseConstants", "fold": "finalFoldConstant",
                    "barrett": f"finalWords {output}"}[r.kind]
        lines += [f"def {name}Words : List Nat := {numeral_words(r.words)}",
                  f"theorem {name}Checked : {name}Words = {template} := by decide +kernel"]
        names.append(name+"Checked")
        if r.kind == "barrett":
            lines += [f"theorem {name}Residue (s : FinalState) (k : s.x 12 = Makoto.Crc64Fold.foldToWord)"
                      " (a : s.x 9 = Makoto.Crc64Fold.reciprocal) (b : s.x 8 = Makoto.Crc64Fold.reductionPolynomial) :"
                      f" finalize {name}Words s {output} = some (Makoto.Crc64Fold.laneRemainder"
                      " (Makoto.Crc64Fold.lo (s.v 1)) (Makoto.Crc64Fold.hi (s.v 1))) :="
                      f" final_correct {name}Checked (by decide) s k a b"]
            names.append(name+"Residue")
        if mutations:
            index = len(r.words)-2
            lines += [f"theorem {name}Mutation : {name}Words.set {index} {r.words[index] ^ 32}"
                      f" ≠ {template} := by decide +kernel"]
            names.append(name+"Mutation")
    names += ["Norito.Crc64Machine.wire_lane", "Norito.Crc64Machine.loop_control",
              "Norito.Crc64Machine.pointer_advance", "Norito.Crc64Machine.init_control",
              "Norito.Crc64Machine.eight_remainders", "Norito.Crc64Machine.Residual.shapes_sound",
              "Norito.Crc64Machine.Residual.scalar_guards", "Norito.Crc64Machine.Residual.remainder_checked",
              "Norito.Crc64Schedule.complete_wire_result", "Norito.Crc64Schedule.wrapper_bounds"]
    lines += ["open Lean in", "run_cmd do", "  for name in [" + ", ".join("``"+n for n in names) + "] do",
              "    for dep in ← collectAxioms name do",
              "      unless #[`propext, `Quot.sound, `Classical.choice].contains dep do",
              '        throwError "{name} depends on disallowed axiom {dep}"']
    with tempfile.TemporaryDirectory(prefix="norito-crc64-machine-") as tmp:
        work = Path(tmp)
        root = work / "audit/Norito"
        root.mkdir(parents=True)
        generated = work / "Crc64Image.lean"
        generated.write_text("\n".join(lines) + "\n")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(work), str(FORMAL/".lake/build/lib/lean"))))
        def run(*args):
            subprocess.run(args, check=True, cwd=FORMAL, env=env)
        run("lean", "-DwarningAsError=true", "-o", root/"Crc64Machine.olean", "audit/Norito/Crc64Machine.lean")
        run("lean", "-DwarningAsError=true", "-o", root/"Crc64Residual.olean", "audit/Norito/Crc64Residual.lean")
        run("lean", "-DwarningAsError=true", "-o", root/"Crc64Schedule.olean", "audit/Norito/Crc64Schedule.lean")
        run("lean", "-DwarningAsError=true", "-R", work, "-o", generated.with_suffix(".olean"), generated)
        run("leanchecker", "Crc64Image")
        if proof_dir is not None:
            shutil.copytree(work, proof_dir)


def check(path, symbol, mutations, proof_dir=None):
    import crc64_edges as edge
    image = Image(path)
    address, code = image.symbol(symbol)
    blocks = loops(code)
    finishes = reductions(code)
    mini, bridges = residual_groups(code, blocks)
    words = struct.unpack(f"<{len(code)//4}I", code)
    edge.check_middle(words, blocks, finishes, mini, bridges, symbol == "_mk_crc64_update")
    entry_tail = edge.check(image, symbol, blocks, finishes)
    covered = set(entry_tail)
    for b in blocks:
        covered.update(range(b.first,b.end))
    for r in finishes:
        covered.update(range(r.first,r.first+len(r.words)))
    for m in mini:
        covered.update(range(m.first,m.first+len(m.ops)+len(m.ctrl)))
    for _,start,ws in bridges:
        covered.update(range(start,start+len(ws)))
    if covered != set(range(len(words))):
        raise ValueError("CRC64 function contains unchecked instruction words")
    mutations_at_edges = edge.mutation_checks(image, symbol, blocks, finishes) if mutations else 0
    prove(blocks, finishes, mini, bridges, mutations, proof_dir)
    return {"image_sha256": hashlib.sha256(image.data).hexdigest(), "symbol": symbol,
            "function_start": address, "function_bytes": len(code),
            "whole_routine_words": len(covered), "entry_and_tail_words": len(entry_tail),
            "entry_and_tail_offsets": sorted(4*i for i in entry_tail),
            "domain": "valid nonwrapping stable source, optional disjoint destination, valid disjoint stack, little-endian AArch64 with PMULL",
            "checked_ranges": [{"start": address+b.first*4, "end": address+b.end*4,
                                "instructions": b.end-b.first, "copy": b.copy, "kind": "strides"} for b in blocks]
                              + [{"start": address+4*r.first, "end": address+4*(r.first+len(r.words)),
                                  "instructions": len(r.words), "kind": r.kind} for r in finishes]
                              + [{"start": address+4*m.first, "end": address+4*(m.first+len(m.ops)+len(m.ctrl)),
                                  "instructions": len(m.ops)+len(m.ctrl), "kind": "absorb" if m.absorb else "merge",
                                  "lanes": m.count, "copy": m.copy} for m in mini]
                              + [{"start": address+4*at, "end": address+4*(at+len(words)), "instructions": len(words),
                                  "copy": copy, "kind": "short-initializer"} for copy, at, words in bridges],
            "mutation_checks": (mutations_at_edges + len(mini) + len(finishes) + sum(3+len(mutation_checks(b.words, b.copy)) for b in blocks)) if mutations else 0}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True)
    parser.add_argument("--symbol", default="_mk_crc64_xz_copy",
                        help="CRC64 function symbol, e.g. _mk_crc64_update in the String benchmark")
    parser.add_argument("--mutations", action="store_true", help="kernel-check negative proofs")
    parser.add_argument("--proof-dir", type=Path, help="retain the checked Lean source and modules in a new directory")
    args = parser.parse_args()
    print(json.dumps(check(args.image, args.symbol, args.mutations, args.proof_dir), sort_keys=True))


if __name__ == "__main__":
    main()
