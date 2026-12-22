"""Propose straight-line specializations for the reached retail code.

Six repeated blocks are checked for arbitrary readers and states.
The setup and scalar prologue are checked directly at each use. A guessed instruction cannot add an axiom
or a new execution rule. Each instruction consumes a checked PC.
"""

BLOCKS = {
    "setup": [(0x89d0, 47), (0x8acc, 20)],
    "enter": [(0x8b1c, 31)],
    "body": [(0x8b98, 156)],
    "leave": [(0x8e08, 98)],
    "prepare": [(0x8f90, 44), (0x927c, 69), (0xa100, 27)],
    "maintenance": [(0xa24c, 26), (0xa240, 3)],
    "payment": [(0xa24c, 13), (0xa2b4, 21), (0xa240, 3)],
    "finish": [(0xa5e8, 30), (0xaa08, 16), (0x9040, 2), (0x904c, 7), (0x8a9c, 12)],
}


def field(word, index, width):
    return (word >> index) & ((1 << width) - 1)


def sign(x, n):
    return (x - (1 << n) if x >> (n-1) else x) % (1 << 64)


def condition(flags, cc):
    z, c = f"{flags}.testBit 2", f"{flags}.testBit 1"
    return {0: z, 1: "!"+z, 2: c, 3: "!"+c, 8: f"({c} && !{z})", 9: f"(!{c} || {z})"}[cc]


def vector(w, x, y, old):
    key = w & 0xffe0fc00
    unary = w & 0xfffffc00
    high, wide = field(w, 30, 1), field(w, 29, 1)
    size = 64+64*high
    if unary in (0x4e183c00, 0x0e013c00, 0x9e660000, 0x1e260000):
        return "x", {0x4e183c00: f"{x} >>> 64", 0x0e013c00: f"cut {x} 8",
                     0x9e660000: x, 0x1e260000: f"cut {x} 32"}[unary]
    if unary == 0x5ef1b800:
        return "q", f"cut ({x} + ({x} >>> 64)) 64"
    if unary == 0x2e303800:
        return "q", f"((List.range 8).map (fun j => field {x} (8*j) 8)).sum"
    if unary in (0x2e30a800, 0x6e30a800):
        return "q", f"(List.range {size//8}).foldl (fun a j => max a (field {x} (8*j) 8)) 0"
    if unary in (0x2f08a400, 0x2f10a400, 0x6f10a400):
        wd = field(w, 16, 5)
        return "q", f"lanes {64//wd} {wd*2} (fun j => field {x} ({64*high}+j*{wd}) {wd})"
    if key in (0x2ea01000, 0x6ea01000):
        return "q", f"lanes 2 64 (fun j => field {x} (64*j) 64 + field {y} ({64*high}+32*j) 32)"
    a, b = f"field {x} (64*j) 64", f"field {y} (64*j) 64"
    if w & 0xffffffe0 == 0x6f00e400:
        z = "0"
    elif w & 0xfff8fc00 == 0x0f00e400:
        byte = field(w, 16, 3) * 32 + field(w, 5, 5)
        z = f"lanes 8 8 (fun _ => {byte})"
    elif key in (0x4ee08400, 0x6ee08400):
        expr = f"pad ({a}) - {b}" if wide else f"{a} + {b}"
        z = f"lanes 2 64 (fun j => {expr})"
    elif key in (0x4ee08c00, 0x6ee03400) or unary == 0x4ee09800:
        cond = (f"{a} &&& {b} != 0" if key == 0x4ee08c00 else
                f"decide ({a} > {b})" if key == 0x6ee03400 else f"{a} == 0")
        z = f"lanes 2 64 (fun j => if {cond} then mask 64 else 0)"
    elif key in (0x0e208400, 0x2e208c00):
        a, b = f"field {x} (8*j) 8", f"field {y} (8*j) 8"
        expr = f"{a} + {b}" if key == 0xe208400 else f"if {a} == {b} then 255 else 0"
        z = f"lanes 8 8 (fun j => {expr})"
    elif key in (0xe201c00, 0x4e201c00):
        z = f"{x} &&& {y}"
    elif key in (0xea01c00, 0x4ea01c00):
        z = f"{x} ||| {y}"
    elif key in (0x2e201c00, 0x6e201c00):
        z = f"{x} ^^^ {y}"
    elif key == 0x4e601c00:
        z = f"{x} &&& (mask 128 - {y})"
    elif key == 0x2e601c00:
        z = f"({x} &&& {old}) ||| ({y} &&& (mask 128 - {old}))"
    else:
        raise ValueError(f"unknown SIMD {w:#x}")
    return "q", f"cut ({z}) {size}"


def words(boot, name):
    for start, count in BLOCKS[name]:
        for i in range(count):
            pc = 0x1001b0000 + start + 4*i
            pos = pc - 0x100174000 + 5416
            yield pc, int.from_bytes(boot[pos:pos+4], "little")


def specialize(ops):
    r = [f"s.regs.r{i}" for i in range(65)]
    stack, nxt, ok = "s.stack", "s.pc", "s.ok"
    lines = []

    def bind(expr):
        name = f"v{len(lines)}"
        lines.append(f"  let {name} := {expr}")
        return name

    def x(i):
        return "0" if i == 31 else r[i]

    def put(i, expr, simd=False):
        if simd or i != 31:
            r[33+i if simd else i] = bind(f"cut ({expr}) {128 if simd else 64}")

    for pc, w in ops:
        if nxt != hex(pc):
            ok = bind(f"({nxt} == {hex(pc)}) && {ok}")
        nxt = hex(pc+4)
        d, n, t, m = w & 31, field(w, 5, 5), field(w, 10, 5), field(w, 16, 5)
        key, op = w & 0xffe0fc00, w >> 24
        a, b, f = x(n), x(m), r[32]
        bits = 64 if w >> 31 else 32
        if w & 0xa000000 == 0x8000000:
            tag = w >> 22
            pair = tag in (0x2a4, 0x2a5, 0x1b3, 0x1b4, 0x1b5, 0x1b6, 0x2b4, 0x2b5)
            simd = field(w, 26, 1)
            size = 1 if tag in (0xe0, 0xe1) else 16 if tag in (0x2b4, 0x2b5) else 8
            if pair:
                delta = sign(field(w, 15, 7), 7)*size
            elif tag in (0x3e4, 0x3e5):
                delta = field(w, 10, 12)*size
            elif key in (0x38606800, 0xf8607800, 0xfc606800):
                delta = f"{b} * {size if w & 4096 else 1}"
            elif tag in (0xe0, 0x3e0, 0x3e1) and not field(w, 10, 2):
                delta = sign(field(w, 12, 9), 9)
            else:
                raise ValueError(f"unknown transfer {w:#x}")
            adjusted = bind(f"cut ({delta} + {r[n]}) 64")
            addr, width = (r[n] if tag == 0x1b3 else adjusted), size*(2 if pair else 1)
            if w & (1 << 22):
                v = bind(f"fetch {stack} {addr} {width}")
                ok = bind(f"{v}.2 && {ok}")
                put(d, f"cut {v}.1 {size*8}", simd)
                if pair:
                    put(t, f"{v}.1 >>> {size*8}", simd)
            else:
                lo, hi = (r[33+d], r[33+t]) if simd else (x(d), x(t))
                upper = f"cut {hi} {size*8} <<< {size*8}" if pair else "0"
                val = bind(f"cut {lo} {size*8} + ({upper})")
                stack = bind(f"write {stack} ({addr} - base) {width} {val}")
                ok = bind(f"storeOK {addr} {width} && {ok}")
            if tag in (0x1b3, 0x1b6):
                r[n] = adjusted
        elif w & 0x1c000000 == 0x14000000:
            if w == 0xd65f03c0:
                nxt = r[30]
            elif w >> 26 in (5, 37):
                if w >> 31:
                    r[30] = f"({nxt} : Nat)"
                nxt = hex((pc+sign(field(w, 0, 26), 26)*4) % (1 << 64))
            else:
                length = 14 if op == 0x37 else 19
                target = (pc+sign(field(w, 5, length), length)*4) % (1 << 64)
                if op == 0x54:
                    cond = condition(f, d)
                elif op == 0x37:
                    cond = f"{x(d)}.testBit {field(w, 19, 5)}"
                else:
                    cond = f"(cut {x(d)} {bits} == 0) != {'true' if op & 1 else 'false'}"
                nxt = bind(f"if {cond} then {hex(target)} else {nxt}")
        elif w & 0xe000000 == 0xe000000:
            dest, expr = vector(w, r[33+n], r[33+m], r[33+d])
            put(d, expr, dest == "q")
        elif op in (0x91, 0xd1, 0xb1, 0xf1, 0x71):
            y = field(w, 10, 12) << (12 if field(w, 22, 1) else 0)
            sub = field(w, 30, 1)
            z = bind(f"arithmetic {bits} {r[n]} {y} {sub} {str(bool(sub)).lower()}")
            if field(w, 29, 1):
                r[32] = z+".2"
                put(d, z+".1")
            else:
                r[d] = z+".1"
        elif key in (0x8b000000, 0xab000000, 0xcb000000, 0xeb000000, 0x9a000000, 0xba000000, 0xfa000000):
            sub = field(w, 30, 1)
            carry = str(sub) if op & 1 else f"(field {f} 1 1)"
            z = bind(f"arithmetic {bits} {a} {b} {carry} {str(bool(sub)).lower()}")
            if field(w, 29, 1):
                r[32] = z+".2"
            put(d, z+".1")
        elif key in (0x9a803400, 0x1a803400):
            put(d, f"cut (if {condition(f, field(w, 12, 4))} then {a} else {b}+1) {bits}")
        elif key in (0xfa400000, 0xfa402000, 0xfa400800, 0x7a400800, 0x7a401800):
            y = m if field(w, 11, 1) else b
            cond = condition(f, field(w, 12, 4))
            r[32] = bind(f"if {cond} then (arithmetic {bits} {a} {y} 1 true).2 else {w&15}")
        elif op in (0x52, 0xd2, 0x72) and field(w, 23, 1):
            assert op != 0x72
            put(d, f"cut (0 ||| ({field(w,5,16)} <<< {field(w,21,2)*16})) {bits}")
        elif op in (0x12, 0x32, 0x72):
            ones, rot = (1 << (field(w, 10, 6)+1))-1, field(w, 16, 6)
            imm = ((ones >> rot) | (ones << (32-rot))) & 0xffffffff
            v = bind(f"cut ({a} ||| {imm}) 32" if op == 0x32 else f"{a} &&& {imm}")
            if op == 0x72:
                r[32] = bind(f"nz 32 {v}")
            put(d, v)
        elif key in (0xaa000000, 0x2a000000):
            put(d, f"cut ({a} ||| {b}) {bits}")
        elif key == 0xaa200000:
            put(d, f"{a} ||| (mask 64 - {b})")
        elif w & 0xfffffc00 == 0xd37df000:
            put(d, f"{a} <<< 3")
        elif w & 0xfffffc00 == 0xd350fc00:
            put(d, f"{a} >>> 16")
        else:
            raise ValueError(f"unsupported scalar {w:#x}")
    return "\n".join(lines)+f"\n  ⟨{nxt},⟨{','.join(r)}⟩,{stack},{ok}⟩"


def generate(boot):
    yield "TrajectoryProgram", """import Trajectory
namespace NiuePay.Trajectory
open RetailDecode
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
set_option linter.unusedVariables false
""" + "".join(f"""
def {name} (fetch : Reader) (s : Frame) : Frame :=
{specialize(words(boot, name))}
""" for name in BLOCKS) + "\nend NiuePay.Trajectory\n"
    edges = []
    for name in BLOCKS:
        code = ", ".join(f"({pc:#x},{w:#x})" for pc, w in words(boot, name))
        declaration = f"def {name}Code : List (Nat × Nat) := [{code}]"
        if name in ("setup", "prepare"):
            edges.append(declaration)
            continue
        dependency = "TrajectoryProgram"
        extra = ""
        proof = "kernel_refl"
        if name in ("maintenance", "payment"):
            dependency = "TrajectoryScalar"
            body = specialize(words(boot, name)).replace("arithmetic ", "alu ")
            extra = f"""
open RetailDecode
private def {name}Fast (alu : Arithmetic) (fetch : Reader) (s : Frame) : Frame :=
{body}
private theorem {name}_shape (alu : Arithmetic) (fetch : Reader) (s : Frame) :
    expand alu {name}Code fetch s = {name}Fast alu fetch s := by kernel_refl
private theorem {name}_fixed : {name}Fast arithmetic = {name} := by kernel_refl
"""
            proof = f"\n  rw [← standard,{name}_shape,{name}_fixed]"
        yield "Trajectory"+name.capitalize(), f"""import TrajectoryRefl
import {dependency}
namespace NiuePay.Trajectory
set_option maxHeartbeats 30000000
set_option maxRecDepth 131072
{declaration}
{extra}theorem {name}_eq (fetch : Reader) (s : Frame) :
    eval {name}Code fetch s = {name} fetch s := by{'' if extra else ' '}{proof}
#print axioms {name}_eq
end NiuePay.Trajectory
"""
    yield "TrajectoryEdges", ("import TrajectoryProgram\nnamespace NiuePay.Trajectory\n"
                              + "\n".join(edges)+"\nend NiuePay.Trajectory\n")
