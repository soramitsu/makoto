"""Capstone and symbolic memory bindings for the private assertion handler.

The native reader checks the fetched words, decoded control flow and Lean
sources against the image. Keep the external instruction semantics and
symbolic stack replay independent of the native extraction.
"""
from copy import copy
from dataclasses import replace
import json
from pathlib import Path
import sys

if __package__:
    from . import isa_runtime as rt
else:
    import isa_runtime as rt

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from core_binding import encoded, run_checker
sys.path.pop(0)

PACKAGE = "reconciliation/handler_checks"
check, equal, BASE = rt.check, rt.equal, rt.BASE
HERE = Path(__file__).resolve().parent
# Consecutive fetch ranges in execution order. Calls can target PC+4.
RANGES = ((0x45b78, 9), (0x4457c, 5), (0x45fd0, 23), (0x46070, 13),
          (0x40ddc, 8), (0x408a8, 20), (0x21494, 13))
PC = tuple(start + 4*i for start, n in RANGES for i in range(n))
EDGES = {
    0x45b98: ("bl", 0x4457c), 0x4458c: ("b", 0x45fd0), 0x45ff4: ("cbnz", 0x4602c),
    0x46028: ("b", 0x46070), 0x46078: ("bl", 0x4607c), 0x460a0: ("bl", 0x40ddc),
    0x40df8: ("bl", 0x408a8), 0x408b0: ("bl", 0x408b4), 0x408cc: ("tbnz", 0x408fc),
    0x408f4: ("bl", 0x21494),
}
SP = {0x45b78: -32, 0x45fd0: -176, 0x4607c: -240, 0x40ddc: -288,
      0x408a8: -304, 0x408b4: -368, 0x21494: -608}
EXPECTED = dict(words=91, blocks=7, calls=6, branches=2, conditional=2,
                loads=8, stores=53, stack_bytes=608, initialized_bytes=418,
                sha256="7aa5f546de07ca4d8a2a86604b6aa3ff5cf4105959d5f448038960408d10ba92")


def _operand(tag, value):
    if tag == 0:
        return value
    if tag == 1:
        return rt.STACK - (-value) if value < 0 else rt.STACK + value
    if tag == 2:
        return BASE + value
    if tag == 3:
        return rt.mem.SAVED[f"x{value}"]
    raise ValueError("unknown handler operand")


def _transfers():
    plan = json.loads(run_checker(PACKAGE, ["transfers"], []))
    return tuple({pc: (at, width, *(_operand(*value) for value in operands))
                  for pc, at, width, *operands in group} for group in plan)


def _bind(data, ops):
    observed = []
    for op in ops:
        ins = op.ins
        target = ins.operands[-1].imm if ins.mnemonic in ("b", "bl", "tbnz", "cbnz") else None
        observed.append([ins.address, ins.bytes.hex(), ins.mnemonic, target,
                         op.conditional, "x30" in op.changes])
    return run_checker(PACKAGE, ["bind"], [data, encoded([rt.STOP, observed])]).decode()


def _accesses(state, op, write, record):
    at, size, *values = record
    check(len(op.memory) == len(values), "handler transfer count")
    env = [(v, state.regs[k]) for k, v in op.inputs.items()]
    for item, expected in zip(op.memory, values, strict=True):
        check(item.write is write and item.value.size() == 8*size, "handler transfer type")
        equal(rt.mem.evaluate(item.address, env), rt.STACK+at, "handler address")
        value = rt.mem.evaluate(item.value, env) if write else state.read(at, size)
        equal(value, expected, "handler transfer value")
        at += size


def _handoff(state):
    s = rt.STACK
    values = dict(rt.mem.SAVED, sp=s-608, x0=s-368, x1=BASE+0x5d570, x2=BASE+0x5c228,
                  x3=1, x4=0, x6=BASE+0x5c228, x8=s-216, x9=BASE+0x60cd0, x10=1,
                  x29=s-384, x30=BASE+0x408f8)
    check(state.regs.keys() == values.keys() and not state.facts, "handler live set")
    for key, value in values.items():
        equal(state.regs[key], value, "handler register " + key)


def _replay(ops, entry):
    stores, loads = _transfers()
    regs = dict(rt.mem.SAVED, sp=rt.STACK, x0=rt.STACK+96, x1=rt.STACK+112, x30=rt.const(BASE+0x34e4))
    state = rt.mem.State(regs, {}, ())
    depth = reads = writes = 0
    for pc, op, next_pc in zip(PC, ops, (*PC[1:], rt.STOP), strict=True):
        if pc in stores:
            _accesses(state, op, True, stores[pc])
            writes += len(op.memory)
        elif pc in loads:
            _accesses(state, op, False, loads[pc])
            reads += len(op.memory)
        else:
            check(not op.memory, "unexpected handler transfer")
        equal(rt.step(state, op, -608), BASE+next_pc, "handler successor")
        if op.ins.mnemonic == "bl":
            equal(state.regs["x30"], BASE+pc+4, "handler return address")
        depth = SP.get(pc, depth)
        equal(state.regs["sp"], rt.STACK+depth, "handler frame")
    _handoff(state)
    _handoff(entry)
    check(state.memory.keys() == entry.memory.keys(), "handler live bytes")
    for at, (value, lane) in state.memory.items():
        other, index = entry.memory[at]
        check(lane == index and value.eq(other), "handler byte or lane")
    return reads, writes, -depth, len(state.memory)


def _edit(data, ops, entry, command, index, value=None):
    if command == "drop":
        return _bind(data, ops[:-index])
    if command == "target":
        changed = bytearray(data)
        changed[index] ^= value
        other = list(ops)
        other[PC.index(index)] = rt.instruction(bytes(changed), index)
        return _bind(changed, other)
    if command in ("reverse", "truncate", "spill"):
        other = list(ops)
        op = other[index] = copy(ops[index])
        op.memory = list(op.memory)
        if command == "reverse":
            op.memory.reverse()
        elif command == "truncate":
            op.memory.pop()
        else:
            op.memory[0] = replace(op.memory[0], value=rt.const(0, value))
        return _replay(other, entry)
    changed = copy(entry)
    if command == "register":
        changed.regs = {**entry.regs, f"x{index}": rt.const(value)}
        return _handoff(changed)
    if command == "lane":
        changed.memory = dict(entry.memory)
        changed.memory[index] = (entry.memory[index][0], value)
        return _replay(ops, changed)
    raise ValueError("unknown handler control")


def _controls(data, ops, entry, suite="audit"):
    observations = []
    for request in json.loads(run_checker(PACKAGE, ["requests", suite], [])):
        try:
            _edit(data, ops, entry, *request)
        except ValueError as error:
            observations.append(str(error))
        else:
            observations.append(None)
    faults = json.loads(run_checker(PACKAGE, ["check", suite], [encoded(observations)]))
    return dict.fromkeys(faults, True)


def audit(data, ops, entry, *, mutations=False):
    digest = _bind(data, ops)
    loads, stores, frame, count = _replay(ops, entry)
    result = dict(words=len(ops), blocks=len(RANGES), calls=sum(o.ins.mnemonic == "bl" for o in ops),
                  branches=sum(o.ins.mnemonic == "b" for o in ops),
                  conditional=sum(o.conditional for o in ops),
                  loads=loads, stores=stores, stack_bytes=frame, initialized_bytes=count, sha256=digest)
    check(result == EXPECTED, "handler inventory")
    return dict(result, rejected=_controls(data, ops, entry) if mutations else {})


def _table(data, source):
    run_checker(PACKAGE, ["table"], [data, source])


def preflight(data, sources):
    """Validate all eight source snapshots in memory before invoking Lean."""
    static = {"LinkedMach", "Relocated", "CounterTrace", "HandlerTrace",
              "HandlerMemory", "HandlerClosed"}
    inventory = [[key, type(raw) is bytes] for key, raw in sources.items()]
    pairs = []
    for key, raw in sources.items():
        if key in static:
            pairs.extend((raw if type(raw) is bytes else b"", (HERE / (key+".lean")).read_bytes()))
    run_checker(PACKAGE, ["inventory"], [encoded(inventory), *pairs])
    _, bodies = rt.cross.image_regions(data)
    run_checker("reconciliation/image_fields", ["source"], [
        sources["LinkedMachImage"], data, bodies["closure"], bodies["adapter"], bodies["batch"]])
    _table(data, sources["RelocatedTable"])


if __name__ == "__main__":
    if sys.argv[1:] != ["--controls"]:
        raise SystemExit("usage: handler_binding.py --controls")
    image = run_checker(PACKAGE, ["fixture"], [])
    operations, initial = rt.handler_exit(image)
    report = audit(image, operations, initial, mutations=True)
    report["stack_controls"] = _controls(image, operations, initial, "stack")
    print(json.dumps(report, sort_keys=True))
