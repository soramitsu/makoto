"""Symbolic private-stack continuation of the pinned Rust calling sequence.

Observe the thunk that makes the measured call and the assertion path.
The private prefix ends before shared panic state. The extension models
one relaxed increment. Each pc is an offset in the primary linked image.
"""
import json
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

from core_binding import encoded, run_checker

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


# Keep Capstone effects and symbolic memory reads independent of the Makoto
# reader. Both links consume the same steps, with only image pointers moved.
HANDLER = "reconciliation/handler_checks"


def _contract():
    return json.loads(run_checker(HANDLER, ["steps"], ()))


def _arguments(spec, move):
    def value(tag, n):
        if tag == 0:
            return n
        if tag == 1:
            return STACK + n
        if tag == 2:
            return BASE + move(n)
        if tag == 3:
            return mem.SAVED[f"x{n}"]
        raise ValueError("unknown handler operand")
    return [value(*item) for item in spec]


def _registers(spec, move):
    return {**mem.SAVED, **dict(zip(spec, _arguments(spec.values(), move), strict=True))}


def _handoff(state, spec, move):
    values = _registers(spec, move)
    check(state.regs.keys() == values.keys() and not state.facts, "handler live set")
    for key, value in values.items():
        equal(state.regs[key], value, "handler register " + key)


def check_transfers(state, op, write, record):
    at, size, *values = record
    check(len(op.memory) == len(values), "handler transfer count")
    env = [(v, state.regs[k]) for k, v in op.inputs.items()]
    for item, expected in zip(op.memory, values, strict=True):
        check(item.write is write and item.value.size() == 8*size, "handler transfer type")
        equal(mem.evaluate(item.address, env), STACK+at, "handler address")
        value = mem.evaluate(item.value, env) if write else state.read(at, size)
        equal(value, expected, "handler transfer value")
        at += size


def _replay(plan, ops, move, entry=None):
    stores, loads = ({pc:(at, size, *_arguments(values, move))
                      for pc, at, size, *values in group} for group in plan["transfers"])
    regs = _registers(plan["entry"], move)
    regs["x30"] = const(regs["x30"])
    state = mem.State(regs, {}, ())
    reads = writes = 0
    for (offset, after, depth, *edge), op in zip(plan["steps"], ops, strict=True):
        pc = move(offset)
        if edge:
            name, target = edge
            check(op.ins.mnemonic == name and op.ins.operands[-1].imm == BASE+move(target),
                  "wrong handler edge")
        if offset in stores:
            check_transfers(state, op, True, stores[offset])
            writes += len(op.memory)
        elif offset in loads:
            check_transfers(state, op, False, loads[offset])
            reads += len(op.memory)
        else:
            check(not op.memory, "unexpected handler transfer")
        equal(step(state, op, plan["steps"][-1][2]), BASE+move(after), "handler successor")
        if op.ins.mnemonic == "bl":
            equal(state.regs["x30"], BASE+pc+4, "handler return address")
        equal(state.regs["sp"], STACK+depth, "handler SP")
    _handoff(state, plan["handoff"], move)
    if entry is not None:
        check(state.memory.keys() == entry.memory.keys(), "handler live bytes")
        for at, (value, lane) in state.memory.items():
            other, index = entry.memory[at]
            check(lane == index and value.eq(other), "handler byte or lane")
    return state, [reads, writes, -depth, len(state.memory)]


def handler_inventory():
    return json.loads(run_checker(HANDLER, ["expected"], ()))


def relocated_handler(data, move):
    plan = _contract()
    ops = (instruction(data, move(row[0])) for row in plan["steps"])
    state, counts = _replay(plan, ops, move)
    expected = handler_inventory()
    check(counts == [expected[k] for k in ("loads", "stores", "stack_bytes", "initialized_bytes")],
          "handler inventory")
    return state


def _trace(ops):
    observed = []
    for op in ops:
        ins = op.ins
        target = ins.operands[-1].imm if ins.mnemonic in ("b", "bl", "tbnz", "cbnz") else None
        observed.append([ins.address, ins.bytes.hex(), ins.mnemonic, target,
                         op.conditional, "x30" in op.changes])
    return encoded([STOP, observed])


def _same(pc):
    return pc


def _handler_edit(plan, data, ops, entry, command, index, value=None):
    from copy import copy
    from dataclasses import replace
    if command == "drop":
        return run_checker(HANDLER, ["bind"], [data, _trace(ops[:-index])])
    if command == "target":
        changed = bytearray(data)
        changed[index] ^= value
        other = list(ops)
        position = next(i for i, row in enumerate(plan["steps"]) if row[0] == index)
        other[position] = instruction(bytes(changed), index)
        return run_checker(HANDLER, ["bind"], [changed, _trace(other)])
    if command in ("reverse", "truncate", "spill"):
        other = list(ops)
        op = other[index] = copy(ops[index])
        op.memory = list(op.memory)
        if command == "reverse":
            op.memory.reverse()
        elif command == "truncate":
            op.memory.pop()
        else:
            op.memory[0] = replace(op.memory[0], value=const(0, value))
        return _replay(plan, other, _same, entry)
    changed = copy(entry)
    if command == "register":
        changed.regs = {**entry.regs, f"x{index}":const(value)}
        return _handoff(changed, plan["handoff"], _same)
    if command == "lane":
        changed.memory = dict(entry.memory)
        changed.memory[index] = (entry.memory[index][0], value)
        return _replay(plan, ops, _same, changed)
    raise ValueError("unknown handler control")


def handler_report(data, ops, entry, mutations=False, *, stack=False):
    trace = _trace(ops)
    run_checker(HANDLER, ["bind"], [data, trace])
    plan = _contract()
    results = [_replay(plan, ops, _same, entry)[1]]
    for suite in (["audit", "stack"] if stack else ["audit"] if mutations else []):
        failures = []
        for edit in json.loads(run_checker(HANDLER, ["requests", suite], ())):
            try:
                _handler_edit(plan, data, ops, entry, *edit)
            except ValueError as error:
                failures.append(str(error))
            else:
                failures.append(None)
        results.append(failures)
    return json.loads(run_checker(HANDLER, ["report"], [data, trace, encoded(results)]))


if __name__ == "__main__":
    import sys
    if sys.argv[1:] != ["--handler-controls"]:
        raise SystemExit("usage: isa_runtime.py --handler-controls")
    data = run_checker(HANDLER, ["fixture"], ())
    ops, entry = handler_exit(data)
    print(json.dumps(handler_report(data, ops, entry, stack=True), sort_keys=True))
