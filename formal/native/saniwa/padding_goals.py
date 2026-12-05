"""Regenerate full SHA padding-helper byte effects from signed Core and the linked ARM64 words."""

import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from flow import linkage, words
from macho import Image, require
from sha_padding import core_effect, shape


def prelude(code):
    lines = [f"let w{i} : Nat := {word}" for i, word in enumerate(code)]
    return lines + [
        "let rd := fun (w : Nat) => w % 32",
        "let rn := fun (w : Nat) => (w >>> 5) % 32",
        "let rm := fun (w : Nat) => (w >>> 16) % 32",
        "let imm12 := fun (w : Nat) => (w >>> 10) % 4096",
        "let imm16 := fun (w : Nat) => (w >>> 5) % 65536",
    ]


def conjunction(tests):
    return " && ".join(f"({t})" for t in tests)


def writer(fn, size, code):
    params = len(fn["params"]) - 1
    require(not fn["requires"] and len(code) >= 3, "unexpected SHA length-writer domain")
    # 0 denotes zero. The following labels denote distinct unconstrained
    # initial block bytes and little-endian lanes of X1 and, for SHA-512, X2.
    initial = list(range(1, size+1))
    lanes = [tuple(size+1+8*k+j for j in range(8)) for k in range(params)]
    source = core_effect(fn, initial, lanes)
    require(all(0 < label <= size+8*params for label in source), "unrecognized source byte")
    lines = prelude(code) + [
        "let put := fun (r : Nat → Nat → Nat) (d : Nat) (v : Nat → Nat) (i : Nat) => if i = d then v else r i",
        f"let r0 := fun (reg lane : Nat) => {size+1} + 8*(reg-1) + lane",
        "let m0 := fun (i : Nat) => i+1",
    ]
    tests = []
    reg, mem = "r0", "m0"
    for i, word in enumerate(code[:-2]):
        w = f"w{i}"
        if word & 0xfffffc00 == 0xdac00c00:  # REV Xd,Xn
            tests += [f"{w} &&& 0xfffffc00 == 0xdac00c00"]
            val = f"fun j => {reg} (rn {w}) (7-j)"
        elif word & 0xffc0fc00 == 0xd340fc00:  # LSR Xd,Xn,#imm
            shift = f"(({w} >>> 16) % 64)"
            tests += [f"{w} &&& 0xffc0fc00 == 0xd340fc00", f"{shift} % 8 == 0"]
            val = f"fun j => let k := j + {shift}/8; if k < 8 then {reg} (rn {w}) k else 0"
        elif word & 0xffc00000 in (0x39000000, 0xf9000000):
            width = 1 if word >> 30 == 0 else 8
            tests += [f"{w} &&& 0xffc00000 == {word & 0xffc00000}", f"rn {w} == 0",
                      f"0 < rd {w}", f"rd {w} < 31", f"{width}*imm12 {w} + {width} ≤ {size}"]
            lines.append(f"let m{i+1} := fun (i : Nat) => let off := {width}*imm12 {w}; "
                         f"if off ≤ i ∧ i < off+{width} then {reg} (rd {w}) (i-off) else {mem} i")
            mem = f"m{i+1}"
            continue
        else:
            raise ValueError(f"unexpected SHA length-writer opcode {word:#x}")
        # X0 is the live block pointer and X30 is the return continuation.
        # Only caller-saved registers may receive data temporaries.
        tests += [f"0 < rd {w}", f"rd {w} < 18", f"0 < rn {w}", f"rn {w} < 31"]
        lines.append(f"let r{i+1} := put {reg} (rd {w}) ({val})")
        reg = f"r{i+1}"
    last = len(code)-2
    tests += [f"w{last} &&& 0xffe0001f == 0x52800000", f"imm16 w{last} == 0",
              f"w{last+1} == 0xd65f03c0"]
    lines += [f"let native := (List.range {size}).map {mem}", f"let source : List Nat := {source}",
              # Signed relative positions include both sides of the block. The
              # static store bounds above justify leaving those caller bytes alone.
              "let observe := fun (labels : List Nat) (old : Int → BitVec 8) (regs : Nat → Nat → BitVec 8) (q : Int) =>",
              f"  if 0 ≤ q ∧ q < {size} then",
              "    let label := labels[q.toNat]!",
              f"    if label = 0 then 0 else if label ≤ {size} then old (label-1 : Nat) "
              f"else regs (1+(label-{size+1})/8) ((label-{size+1})%8)",
              "  else old q",
              f"({conjunction(tests)}) = true ∧ native = source ∧ observe native = observe source"]
    return "\n  ".join(lines)


def clearer(fn, size, code, pc, bzero):
    require(len(code) == 12 and len(fn["requires"]) == 1, "unexpected SHA zero-tail ABI")
    req = fn["requires"][0]["prop"]["kind"]["Binary"]
    require(req[0] == "Le" and req[1]["kind"]["Lift"]["kind"] == {"Local": 1}
            and req[2]["kind"] == {"Int": str(size)}, "zero-tail source domain changed")
    initial = list(range(1, size+1))
    spans = []
    for start in range(size+1):
        source = core_effect(fn, initial, [start])
        cut = source.index(-1) if -1 in source else size
        require(source == initial[:cut] + [-1]*(size-cut), "source result is not a zeroed suffix")
        spans.append(f"some ({cut}, {size-cut})")
    lines = prelude(code) + [
        "let sx := fun (x bits : Nat) => if x < 2^(bits-1) then (x : Int) else (x : Int) - (2^bits : Nat)",
        f"let branch : Int := {pc+4} + 4*sx ((w1 >>> 5)%2^19) 19",
        f"let call : Int := {pc+32} + 4*sx (w8%2^26) 26",
    ]
    # The stack save/restore pair and the scratch-register dependencies are exact.
    # The public effect intentionally projects away the 16-byte private frame.
    tests = ["w0 &&& 0xffc003ff == 0xf100003f", "w1 &&& 0xff00001f == 0x54000008",
             f"branch == {pc+40}", "w2 == 0xa9bf7bfd", "w3 == 0x910003fd",
             "w4 &&& 0xffe00000 == 0x52800000", "1 < rd w4", "rd w4 < 18",
             "w5 &&& 0xffe0fc00 == 0xcb000000", "rn w5 == rd w4", "rm w5 == 1",
             "1 < rd w5", "rd w5 < 18", "w6 == 0x8b010000",
             "w7 &&& 0xffe0ffff == 0xaa0003e1", "rm w7 == rd w5",
             "w8 >>> 26 == 37", f"call == {bzero}", "w9 == 0xa8c17bfd",
             "w10 &&& 0xffe0001f == 0x52800000", "imm16 w10 == 0", "w11 == 0xd65f03c0"]
    lines += [
        "let step := fun (s : Nat) =>",
        # B.HI skips the entire call. Canonicalize all empty spans so a bypass
        # truly observes identity irrespective of the original start.
        f"  if imm12 w0 < s then some ({size},0) else",
        "  let n := imm16 w4 - s",
        f"  if s ≤ imm16 w4 ∧ s + n ≤ {size} then some (if n = 0 then {size} else s,n) else none",
        f"let native := (List.range {size+1}).map step",
        f"let source : List (Option (Nat × Nat)) := [{','.join(spans)}]",
        f"let observe := fun (rows : List (Option (Nat × Nat))) (s : Fin {size+1}) (old : Int → BitVec 8) (q : Int) =>",
        "  match rows[s.val]! with",
        "  | none => none",
        "  | some (lo, n) => some (if (lo : Int) ≤ q ∧ q < (lo+n : Nat) then 0 else old q)",
        f"({conjunction(tests)}) = true ∧ native = source ∧ observe native = observe source"]
    return "\n  ".join(lines)


def generate(imagefile, corefile):
    core = json.loads(corefile.read_bytes())
    image = Image(imagefile)
    imports, _ = linkage(image)
    bzero, = [addr for addr, symbol in imports.items() if symbol == "_bzero"]
    goals = {}
    for fid,(pc, raw) in image.core_entries(core).items():
        fn = core["fns"][fid]
        mod, name = (fn["name"][k] for k in ("module", "name"))
        if mod not in ("sha2", "sha512") or name not in ("clear_tail", "write_length"):
            continue
        size = shape(fn)
        require(size == (64 if mod == "sha2" else 128), "unexpected SHA block width")
        claim = clearer(fn, size, words(raw), pc, bzero) if name == "clear_tail" else writer(fn, size, words(raw))
        goals[mod+"::"+name] = dict(kind="Padding", address=pc, proposition=claim)
    require(len(goals) == 4, "missing SHA padding function")
    return goals


if __name__ == "__main__":
    print(json.dumps(generate(*(Path(arg) for arg in sys.argv[1:]))))
