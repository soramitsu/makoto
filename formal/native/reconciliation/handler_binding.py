"""Independent coverage and data checks for the linked assertion path.

The static Lean modules in this checkout are trusted source. The two
generated modules must encode the pinned file and its exact site list.
No solver report, executable, or imported object is read as code here.
"""
from copy import copy
from hashlib import sha256
from pathlib import Path
import struct

if __package__:
    from . import image_integrity, isa_runtime as rt
else:
    import image_integrity
    import isa_runtime as rt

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


def _transfers():
    """Offsets are relative to handler entry SP, independent of Capstone."""
    s, r = rt.STACK, rt.mem.SAVED
    # Each record gives the first byte, element size and ordered values.
    stores = {
        0x45b7c: (-16, 8, r["x29"], BASE+0x34e4),
        0x45b84: (-32, 8, s+96, s+112),
        0x45fd4: (-48, 8, s-16, BASE+0x45b9c),
        0x45fdc: (-176, 8, s-32, BASE+0x5c0b0),
        0x45fe0: (-160, 8, s-24, BASE+0x5c0b0),
        0x45ff0: (-144, 8, BASE+0x4d439, 2),
        0x46004: (-112, 8, s-144, BASE+0x13b10),
        0x46014: (-96, 8, s-176, BASE+0x13b30),
        0x4601c: (-80, 8, s-160, BASE+0x13b30),
        0x46080: (-192, 8, s-48, BASE+0x4607c),
        0x46088: (-232, 8, BASE+0x50985, s-112),
        0x46090: (-216, 8, s-232, BASE+0x5c228),
        0x46098: (-200, 2, 1),
        0x40de0: (-256, 8, s-192, BASE+0x460a4),
        0x40dec: (-280, 8, s-232, BASE+0x5c228),
        0x40df0: (-264, 8, s-216),
        0x408a8: (-304, 8, s-256, BASE+0x40dfc),
        0x408b8: (-336, 8, r["x20"], r["x19"]),
        0x408bc: (-320, 8, s-304, BASE+0x408b4),
        0x408d4: (-344, 8, s-280),
        0x408d8: (-368, 8, -1),
        0x214ac: (-384, 8, s-320, BASE+0x408f8),
        0x214b4: (-600, 8, s-368, BASE+0x5d570),
        0x214b8: (-584, 8, BASE+0x5c228),
    }
    for i in range(5):
        stores[0x21498+4*i] = (-464+16*i, 8, r[f"x{28-2*i}"], r[f"x{27-2*i}"])
    loads = {
        0x40de8: (-216, 8, s-232, BASE+0x5c228),
        0x408c4: (-280, 8, s-232),
        0x408c8: (-224, 8, s-112),
        0x408dc: (-272, 8, BASE+0x5c228, s-216),
        0x408e0: (-200, 1, 1),
        0x408e4: (-199, 1, 0),
    }
    return stores, loads


def _bind(data, ops):
    check(len(ops) == len(PC) == len(set(PC)), "handler coverage")
    body = sha256()
    for pc, op in zip(PC, ops, strict=True):
        ins = op.ins
        check(ins.address == BASE+pc, "handler pc")
        raw = data[pc:pc+4]
        check(len(raw) == 4 and raw == ins.bytes, "handler word")
        body.update(raw)
        if pc in EDGES:
            mnemonic, target = EDGES[pc]
            check(ins.mnemonic == mnemonic and ins.operands[-1].imm == BASE+target,
                  "handler edge")
        check(op.conditional == (pc in (0x45ff4, 0x408cc)), "handler predicate")
        check(("x30" in op.changes) == (ins.mnemonic == "bl"), "handler link write")
    check(body.hexdigest() == EXPECTED["sha256"], "handler digest")
    check(rt.STOP == 0x214c8 and data[rt.STOP:rt.STOP+4] == bytes.fromhex("29012af8"),
          "handler boundary")
    return body.hexdigest()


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


def _controls(data, ops, entry):
    rejected = {}

    def reject(reason, fn, *args):
        try:
            fn(*args)
        except ValueError as e:
            check(str(e) == reason, f"unexpected handler rejection {e}")
            rejected[reason] = True
            return
        raise ValueError("accepted change to " + reason)

    reject("handler coverage", _bind, data, ops[:-1])
    # Change the not-taken target in both the file and the decoded operand.
    pc = 0x408cc
    changed = bytearray(data)
    changed[pc] ^= 32
    other = list(ops)
    other[PC.index(pc)] = rt.instruction(bytes(changed), pc)
    reject("handler edge", _bind, changed, other)
    pair = copy(ops[1])
    pair.memory = pair.memory[::-1]
    reject("handler address", _replay, [ops[0], pair, *ops[2:]], entry)
    pair.memory = ops[1].memory[:-1]
    reject("handler transfer count", _replay, [ops[0], pair, *ops[2:]], entry)
    wrong = copy(entry)
    wrong.regs = dict(entry.regs, x18=rt.const(0))
    reject("handler register x18", _handoff, wrong)
    wrong.regs = dict(entry.regs, x10=rt.const(2))
    reject("handler register x10", _handoff, wrong)
    return rejected


def audit(data, ops, entry, *, mutations=False):
    digest = _bind(data, ops)
    loads, stores, frame, count = _replay(ops, entry)
    result = dict(words=len(ops), blocks=len(RANGES), calls=sum(o.ins.mnemonic == "bl" for o in ops),
                  branches=sum(o.ins.mnemonic == "b" for o in ops),
                  conditional=sum(o.conditional for o in ops),
                  loads=loads, stores=stores, stack_bytes=frame, initialized_bytes=count, sha256=digest)
    check(result == EXPECTED, "handler inventory")
    return dict(result, rejected=_controls(data, ops, entry) if mutations else {})


# Both signed links have the same instructions and site list. Check the
# entire generated table, including imports and theorem bodies, after
# independently deriving the rows from the image's little-endian words.
TABLE_SHA256 = "2516135fba4563766fd2a75ef036eb3fe313236561c55861cf2365c7ace9832a"
TABLE_RANGES = ((0x3080, 281), (0x1098c, 77), (0x449d0, 989), (0x3628, 10),
                *RANGES, (0x214c8, 9), (0x21908, 11))
MODULES = {
    "LinkedMach": (), "LinkedMachImage": (), "Relocated": (),
    "RelocatedTable": ("LinkedMach", "LinkedMachImage", "Relocated"),
    "CounterTrace": ("LinkedMach", "LinkedMachImage", "Relocated"),
    "HandlerTrace": ("CounterTrace",), "HandlerMemory": ("CounterTrace",),
    "HandlerClosed": ("HandlerTrace", "HandlerMemory"),
}


def _signed(x, bits):
    sign = 1 << (bits-1)
    return (x ^ sign) - sign


def _row(data, pc):
    """Extract PC fields for this finite instruction set without Capstone."""
    word, = struct.unpack_from("<I", data, pc)
    tag, target = "next", pc+4
    if word & 0x7c000000 == 0x14000000:
        tag = "call" if word >> 31 else "branch"
        target = pc + 4*_signed(word & 0x3ffffff, 26)
    elif word & 0xff000010 == 0x54000000 or word & 0x7e000000 == 0x34000000:
        tag, target = "conditional", pc + 4*_signed((word >> 5) & 0x7ffff, 19)
    elif word & 0x7f000000 == 0x37000000:
        tag, target = "conditional", pc + 4*_signed((word >> 5) & 0x3fff, 14)
    elif word & 0x9f000000 == 0x90000000:
        pages = (((word >> 5) & 0x7ffff) << 2) | ((word >> 29) & 3)
        tag, target = "page", (pc & ~4095) + 4096*_signed(pages, 21)
    elif word == 0xd65f03c0:
        tag = "ret"
    elif word == 0xd63f0120:
        tag = "indirect"
    return f"⟨{pc:#x}, {word:#x}, .{tag}, {target:#x}⟩".encode()


def _table(data, source):
    pcs = sorted(p + 4*i for p, count in TABLE_RANGES for i in range(count))
    check(len(pcs) == len(set(pcs)) == 1468, "handler table coverage")
    marker = b"def sites : List Site := [\n  "
    _, sep, rest = source.partition(marker)
    check(sep and rest.startswith(b",\n  ".join(_row(data, p) for p in pcs) + b"]\n"),
          "handler table rows")
    check(sha256(source).hexdigest() == TABLE_SHA256, "handler table module")


def preflight(data, sources):
    """Validate all eight source snapshots in memory before invoking Lean."""
    check(set(sources) == MODULES.keys(), "handler source inventory")
    _, bodies = rt.cross.image_regions(data)
    loaded = set()
    for name, raw in sources.items():
        check(type(raw) is bytes, "mutable Lean source")
        check(loaded.issuperset(MODULES[name]), "handler dependency order")
        if name == "LinkedMachImage":
            image_integrity.check_lean(raw, data, bodies)
        elif name == "RelocatedTable":
            _table(data, raw)
        else:
            check(raw == (HERE / (name+".lean")).read_bytes(), "different Lean source " + name)
        loaded.add(name)

