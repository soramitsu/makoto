"""Generate A2 return/failure goals for the protected epilogues in a linked Norito library."""

import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import annotate, linkage, words
from macho import Image, require
from release.guards import expected_guarded_entries, guard_site


def proposition(pc, raw, failure, call, terminal, slot, spill):
    # Bit slices, sign extension, both loads from the process guard, the FP load,
    # compare operands and both branch targets stay in the regenerated proposition.
    lines = ["∀ (regs : Nat → BitVec 64) (slide : BitVec 64) (mem : BitVec 64 → BitVec 64),",
             "let sx := fun (n bits : Nat) => if n < 2^(bits-1) then (n : Int) else (n : Int) - (2^bits : Nat)",
             "let put := fun (r : Nat → BitVec 64) (d : Nat) (v : BitVec 64) (i : Nat) => if i = d then v else r i",
             "let r0 := regs"]
    valid = []
    for i, ins in enumerate(raw):
        at = pc + 4*i
        w = f"w{i}"
        lines.append(f"let {w} : Nat := {ins}")
        rd, rn = f"({w} % 32)", f"(({w} >>> 5) % 32)"
        if ins & 0x9f000000 == 0x90000000:
            valid.extend([f"{w} &&& 0x9f000000 == 0x90000000", f"{rd} < 31"])
            delta = f"(sx ((({w} >>> 29) % 4) + 4*(({w} >>> 5)%2^19)) 21)"
            value = f"slide + BitVec.ofInt 64 ({at//4096*4096} + 4096*{delta})"
        elif ins & 0xffc00000 == 0xf9400000:
            valid.extend([f"{w} &&& 0xffc00000 == 0xf9400000", f"{rd} < 31", f"{rn} < 31"])
            value = f"mem (r{i} {rn} + BitVec.ofNat 64 (8*(({w} >>> 10)%4096)))"
        elif ins & 0xffe00c00 == 0xf8400000:
            valid.extend([f"{w} &&& 0xffe00c00 == 0xf8400000", f"{rd} < 31", f"{rn} < 31"])
            value = f"mem (r{i} {rn} + BitVec.ofInt 64 (sx (({w} >>> 12)%512) 9))"
        elif i == 4:
            rm = f"(({w} >>> 16)%32)"
            valid.extend([f"{w} &&& 0xffe0fc1f == 0xeb00001f", f"{rn} < 31", f"{rm} < 31"])
            lines.append(f"let equal := r{i} {rn} == r{i} {rm}")
            continue
        elif i == 5:
            valid.append(f"{w} &&& 0xff00001f == 0x54000001")
            lines.append(f"let branch : Int := {at} + 4*sx (({w} >>> 5)%2^19) 19")
            continue
        else:
            raise ValueError("unknown protected instruction")
        lines.append(f"let r{i+1} := put r{i} {rd} ({value})")
    lines.extend([f"let call : Nat := {call}", f"let abort : Int := {failure} + 4*sx (call%2^26) 26"])
    valid.append("call >>> 26 == 37")
    conditions = " && ".join(f"({v})" for v in valid)
    lines += [f"({conditions}) = true ∧",
              f"(if equal then ({pc+24} : Int) else branch) =",
              f" (if mem (mem (slide + {slot})) = mem (regs 29 + {spill % 2**64}) then {pc+24} else {failure}) ∧",
              f"abort = {terminal}"]
    return "\n  ".join(lines)


def generate(imagefile, corefile, *, controls=None):
    image = Image(imagefile)
    core = json.loads(corefile.read_bytes())
    starts = set(image.starts)
    imports, probes = linkage(image)
    terminal, = (p for p, name in imports.items() if name == "___stack_chk_fail")
    slot, = (p for p, binding in image.bind_names.items() if binding == ("___stack_chk_guard", 1, 0))
    names = {pc: "::".join(core["fns"][i]["name"][k] for k in ("module", "name"))
             for i, (pc, _) in image.core_entries(core).items()}
    expected = expected_guarded_entries(set(names.values()))
    goals = {}
    for start in image.starts:
        code = words(image._function_bytes(start))
        depths, _ = annotate(start, code, starts, imports, probes)
        g = guard_site(image, start, code, depths, terminal, slot)
        if g is None:
            continue
        pc = g["checkAt"]
        raw = words(image.read(pc, 24))
        call, = words(image.read(g["failure"], 4))
        def claim(instructions, transfer):
            return proposition(pc, instructions, g["failure"], transfer, terminal, slot, g["fp_offset"])

        goals[names[start]] = {"kind": "Guard", "address": pc, "proposition": claim(raw, call)}
        if controls is not None and not controls:
            # Make the comparison test a register against itself. With identity
            # memory and zeroed registers the real guard and spill are different.
            self_compare = (raw[4] & ~(31 << 16)) | (((raw[4] >> 5) & 31) << 16)
            controls.update(wrongCompare=claim([*raw[:4], self_compare, raw[5]], call),
                            invertedCondition=claim([*raw[:5], raw[5] ^ 1], call),
                            wrongCallee=claim(raw, call ^ 1))
    require(goals.keys() == expected, "portable guard proofs omitted a protected routine")
    return goals


if __name__ == "__main__":
    print(json.dumps(generate(*(Path(arg) for arg in sys.argv[1:]))))
