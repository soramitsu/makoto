"""Translate the four AArch64 instructions used to count a LEB128 prefix."""

import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from flow import words
from macho import Image, require


# A release entry can inline the count twice, for separate nested lengths.
SITES = {
    "encoder::write_length": 1, "encoder::write_count": 1, "encoder::write_tag": 1,
    "payload::length_size": 1, "payload::write_length": 1, "payload::write_count": 1,
    "payload::write_tag": 1, "payload::finish_field": 2, "payload::varint_width": 1,
    "payload::prefix_width": 1, "payload::put_prefix": 1, "payload::put_span": 2,
    "text::write": 2,
}


def locate(body):
    """Recognize the opcode families only. Shift counts, operands and targets remain symbolic."""
    for index, seq in enumerate(zip(body, body[1:], body[2:], body[3:])):
        a, b, c, d = seq
        if (a & 0xffc00000 == 0xd3400000 and b & 0xffc00000 == 0xd3400000
                and c & 0xff800000 == 0x91000000 and d & 0x7e000000 == 0x34000000):
            yield index, seq


def proposition(pc, seq):
    # The reference allocates the three physical destinations at this occurrence.
    # Lean computes all source operands, immediates, actual destinations and PC-relative
    # branch arithmetic from the four raw words independently of that allocation.
    scratch, value, count = [w % 32 for w in seq[:3]]
    lines = [f"let w{i} : Nat := {w}" for i, w in enumerate(seq)]
    lines += [
        f"let pc : Int := {pc}",
        "let rd := fun (w : Nat) => w % 32",
        "let rn := fun (w : Nat) => (w >>> 5) % 32",
        "let sh := fun (w : Nat) => (w >>> 16) % 64",
        "let put := fun (r : Nat → BitVec 64) (d : Nat) (v : BitVec 64) (i : Nat) => if i = d then v else r i",
        "let sx19 := fun (x : Nat) => if x < 2^18 then (x : Int) else (x : Int) - 2^19",
        "let native := fun (r : Nat → BitVec 64) =>",
        "  let r1 := put r (rd w0) (r (rn w0) >>> sh w0)",
        "  let r2 := put r1 (rd w1) (r1 (rn w1) >>> sh w1)",
        "  let imm := ((w2 >>> 10) % 4096) <<< (12 * ((w2 >>> 22) % 2))",
        "  let r3 := put r2 (rd w2) (r2 (rn w2) + BitVec.ofNat 64 imm)",
        "  let target := pc + 12 + 4 * sx19 ((w3 >>> 5) % 2^19)",
        "  let take := if (w3 >>> 24) % 2 = 1 then r3 (rd w3) != 0 else r3 (rd w3) == 0",
        "  (if take then target else pc + 16, r3)",
        "let reference := fun (r : Nat → BitVec 64) =>",
        f"  let rest := r {value} >>> 7",
        f"  let result := put (put (put r {scratch} (r {value} >>> 14)) {value} rest) {count} (r {count} + 1)",
        "  (if (128 : BitVec 64) ≤ rest then pc else pc + 16, result)",
        # LSR X is the UBFM X alias with imms=63. ADD X, CB[N]Z X must
        # preserve flags. Exclude the XZR/SP encodings for every operand.
        "let valid := (w0 &&& 0xffc0fc00 == 0xd340fc00) && (w1 &&& 0xffc0fc00 == 0xd340fc00) &&",
        "  (w2 &&& 0xff800000 == 0x91000000) && (w3 &&& 0xfe000000 == 0xb4000000) &&",
        "  (rd w0 < 31) && (rn w0 < 31) && (rd w1 < 31) && (rn w1 < 31) &&",
        "  (rd w2 < 31) && (rn w2 < 31) && (rd w3 < 31) &&",
        "  (rd w0 != rd w1) && (rd w0 != rd w2) && (rd w1 != rd w2)",
        # Equality as a function includes every initial and final register and
        # the actual branch PC. Well-foundedness excludes an infinite backedge.
        "valid = true ∧ native = reference ∧",
        "  WellFounded (fun next prev => native prev = (pc, next))",
    ]
    return "\n  ".join(lines), value


def generate(imagefile, corefile):
    image = Image(imagefile)
    core = json.loads(corefile.read_bytes())
    goals = {}
    occurrences = {}
    for fid, (address, raw) in image.core_entries(core).items():
        name = "::".join(core["fns"][fid]["name"][k] for k in ("module", "name"))
        for ordinal, (index, seq) in enumerate(locate(words(raw)), 1):
            pc = address + 4*index
            claim, value = proposition(pc, seq)
            goals[f"{name}/length-loop-{ordinal}"] = dict(kind="LengthLoop", address=pc,
                                                          proposition=claim, value=value)
            occurrences[name] = ordinal
    require(occurrences == SITES, "unexpected inventory of release inlined length counters")
    return goals


if __name__ == "__main__":
    print(json.dumps(generate(*(Path(arg) for arg in sys.argv[1:]))))
