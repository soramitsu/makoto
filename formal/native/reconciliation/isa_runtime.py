"""Symbolic private-stack continuation of the pinned Rust calling sequence.

Observe the thunk that makes the measured call and the assertion path.
The private prefix ends before shared panic state. The extension models
one relaxed increment. Each pc is an offset in the primary linked image.
"""
import struct

import capstone
import z3 as z

if __package__:
    from . import isa_memory as mem, isa_crosscheck as cross
    from .isa_crosscheck_spec import Access, Effects, check, const, resize
else:
    import isa_memory as mem
    import isa_crosscheck as cross
    from isa_crosscheck_spec import Access, Effects, check, const, resize

THUNK = 0x3628
PANIC = 0x45b78
STOP = 0x214c8
BASE = cross.BASE
# Quantify over every 16-byte aligned entry stack pointer. The runtime
# tests the low bit of a frame pointer when choosing its formatting path.
STACK = z.Concat(z.BitVec("aligned_sp", 60), const(0, 4))


class RuntimeEffects(Effects):
    def interpret(self, op, args):
        if op == "strh":
            self.transfer(op, args)
            item, = self.memory
            self.memory[0] = Access(True, item.address, resize(item.value, 16))
        elif op == "adrp":
            self.put(args[0].reg, const(args[1].imm))
        elif op == "ldadd":
            # One relaxed RMW. The two trace entries describe its read
            # and write values for comparison with sequential p-code.
            check(bytes(self.ins.bytes) == bytes.fromhex("29012af8")
                  and [self.ins.reg_name(r) for r in
                       (args[0].reg, args[1].reg, args[2].mem.base)] == ["x10", "x9", "x9"],
                  "unknown atomic operation")
            prior = z.BitVec("read0", 64)
            address = self.read(args[2].mem.base)
            self.memory = [Access(False, address, prior),
                           Access(True, address, prior + self.read(args[0].reg))]
            self.put(args[1].reg, prior)
        elif op == "blr":
            self.changes["x30"] = self.changes["pc"]
            self.changes["pc"] = self.read(args[0].reg)
        else:
            super().interpret(op, args)


def instruction(data, pc):
    check(pc % 4 == 0 and 2104 <= pc < 2104+0x49920, "outside linked text")
    decoder = capstone.Cs(capstone.CS_ARCH_ARM64, capstone.CS_MODE_ARM)
    decoder.detail = True
    ins, = decoder.disasm(data[pc:pc+4], BASE+pc)
    return RuntimeEffects(ins)


def equal(x, y, label):
    check(z.is_true(z.simplify(x == y)), label)


def step(s, op, bottom, *, capture=None):
    """No undefined register or padding byte may influence the next state."""
    check(op.inputs.keys() <= s.regs.keys(), "undefined register")
    env = [(v, s.regs[name]) for name, v in op.inputs.items()]
    ev = lambda v: mem.evaluate(v, env)
    old = mem.offset(s.regs["sp"], STACK)
    new = mem.offset(ev(op.changes["sp"]), STACK) if "sp" in op.changes else old
    check(new is not None and bottom <= new <= 0 and new % 16 == 0, "invalid frame")
    for item in op.memory:
        address = ev(item.address)
        size = item.size
        if capture is not None and address.eq(capture):
            check(not item.write and size == 8, "capture access")
            env.append((item.value, HEADER))
            continue
        at = mem.offset(address, STACK)
        check(at is not None and min(old, new) <= at and at+size <= 0
              and at % size == 0, "nonprivate or misaligned access")
        if item.write:
            s.write(at, ev(item.value))
        else:
            env.append((item.value, s.read(at, size)))
    for key, value in op.changes.items():
        if key != "pc":
            s.regs[key] = ev(value)
    for at in range(old, new):
        s.memory.pop(at, None)
    return ev(op.changes["pc"])


CAPTURE, HEADER, OUTPUT = z.BitVecs("outer_capture column_headers tuple_output", 64)


def thunk(data):
    regs = dict(mem.SAVED, sp=STACK, x0=CAPTURE, x8=OUTPUT)
    s = mem.State(regs, {}, ())
    sites = []
    for i in range(10):
        pc = THUNK+4*i
        op = instruction(data, pc)
        sites.append(op)
        dst = step(s, op, -32, capture=CAPTURE)
        if i == 6:
            equal(dst, BASE+0x3080, "closure call target")
            equal(s.regs["sp"], STACK-32, "closure frame")
            equal(s.regs["x0"], STACK-24, "closure capture")
            equal(s.read(-24, 8), HEADER, "capture contents")
            equal(s.regs["x8"], OUTPUT, "tuple output")
            equal(s.regs["x30"], BASE+pc+4, "continuation")
            # The closure preserves nonvolatile registers and writes
            # to its result and deeper stack only. Forget volatile state.
            s.regs = {k: v for k, v in s.regs.items() if k in mem.SAVED or k == "sp"}
            for j in range(8,16):
                k = f"q{j}"
                s.regs[k] = z.Concat(mem.fresh(), z.Extract(63,0,s.regs[k]))
        elif i == 9:
            equal(dst, mem.SAVED["x30"], "outer return target")
            equal(s.regs["sp"], STACK, "outer return SP")
            for k, v in mem.SAVED.items():
                equal(z.Extract(63,0,s.regs[k]), z.Extract(63,0,v), "outer nonvolatile state")
            check(not s.memory, "outer live frame")
        else:
            equal(dst, BASE+pc+4, "outer next pc")
    return sites


def handler_exit(data):
    # The caller proves each edge gives these two pointers and has a
    # live 176-byte caller frame. Leave all caller storage unreadable.
    regs = dict(mem.SAVED, sp=STACK, x0=STACK+96, x1=STACK+112, x30=const(BASE+0x34e4))
    s = mem.State(regs, {}, ())
    pc, seen, sites = PANIC, set(), []
    while pc != STOP:
        check(pc not in seen and len(sites) < 91, "unknown runtime continuation")
        seen.add(pc)
        op = instruction(data, pc)
        sites.append(op)
        dst = step(s, op, -608)
        check(z.is_bv_value(dst), "undetermined runtime branch")
        pc = dst.as_long() - BASE
    check(len(sites) == 91 and struct.unpack_from("<I", data, STOP)[0] == 0xf82a0129,
          "unexpected atomic boundary")
    # The two comparison objects are still referred to indirectly. Only
    # the pointers have been moved. Neither object has yet been read.
    for at, expected in ((-32, STACK+96), (-24, STACK+112), (-176, STACK-32),
                         (-160, STACK-24), (-168, BASE+0x5c0b0), (-152, BASE+0x5c0b0),
                         (-232, BASE+0x50985), (-224, STACK-112),
                         (-216, STACK-232), (-208, BASE+0x5c228)):
        equal(s.read(at, 8), expected, "assertion object")
    for key, value in dict(sp=STACK-608, x0=STACK-368, x1=BASE+0x5d570,
                           x2=BASE+0x5c228, x3=1, x4=0, x9=BASE+0x60cd0, x10=1).items():
        equal(s.regs[key], value, "runtime boundary " + key)
    return sites, s


def handler(data):
    sites, _ = handler_exit(data)
    return sites


def regions(data):
    return {"thunk": thunk(data), "handler": handler(data)}


def controls(data):
    # Change address calculations without relying on a file hash check.
    edits = [
        (THUNK+20, 1 << 10, thunk, "closure capture"),
        (THUNK+24, 1, thunk, "closure call target"),
        (THUNK+32, 1 << 10, thunk, "invalid frame"),
        (PANIC, 1 << 10, handler, "invalid frame"),
        (PANIC+12, 1, handler, "assertion object"),
        (0x46098, 23, handler, "runtime boundary x3"),
        (0x214c0, 1 << 10, handler, "runtime boundary x9"),
        (STOP, 1, handler, "unexpected atomic boundary"),
    ]
    rejected = {}
    for at, mask, run, expected in edits:
        changed = bytearray(data)
        struct.pack_into("<I", changed, at, struct.unpack_from("<I", data, at)[0] ^ mask)
        try:
            run(bytes(changed))
        except ValueError as e:
            if expected != str(e):
                raise ValueError(f"wrong rejection at {at:#x}: {e}") from e
            rejected[hex(at)] = str(e)
        else:
            raise ValueError(f"missed edit at {at:#x}")
    return rejected

