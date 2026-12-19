"""Check the grouped chain's real callers and both panic-counter exits.

Use the collected link as an instruction identity after reversing checked
relocations. Execute *actual* grouped instructions symbolically. Calls out
of the batch are covered separately. At this interface a valid batch may
return arbitrary ledger words, count and status while preserving its ABI.
The host supplies readable stable columns, disjoint writable memory and the
loaded image. Stop before entering the TLV resolver or diagnostic routine.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import struct
from tempfile import TemporaryDirectory

import z3 as z

if __package__:
    from . import arm, driver, handler_binding as handler, image_integrity as integrity
    from . import isa_caller as caller, isa_memory as mem, isa_relocated as relocated
    from . import isa_runtime as rt, path_evidence, vector_step
else:
    import arm
    import driver
    import handler_binding as handler
    import image_integrity as integrity
    import isa_caller as caller
    import isa_memory as mem
    import isa_relocated as relocated
    import isa_runtime as rt
    import path_evidence
    import vector_step

check, BASE = mem.check, rt.BASE
CLOSURE, ADAPTER, BATCH, THUNK = caller.CLOSURE, caller.ADAPTER, mem.BATCH, rt.THUNK
SHIFT = 0xf00
PANIC = caller.PANIC + SHIFT
CLOSURE_BL = CLOSURE + 280*4
# SHA-256 of each unmodified region in image_integrity.PRIMARY, in fetch order.
DIGESTS = {
    "closure": "5dfa17216e9bafd1263743d121675b1995fbacb8e36c058eb35703136955fa73",
    "adapter": "c077971cd52228f443ff1305a20ee05e044cbf8ad66f1279e7e21e0385f3c693",
    "thunk": "5673c9bdf738332aebc72841da66b80c41d66bec7bb604def5a5dee6966b8570",
    "handler": handler.EXPECTED["sha256"],
    "counter": "81e046bc169cc10d6d77a20e4f2526233ef8433da4c10ef8d60b965d143902fd",
}
REGIONS = {"closure": tuple(range(CLOSURE, CLOSURE+281*4, 4)),
           "adapter": tuple(range(ADAPTER, ADAPTER+77*4, 4)),
           "thunk": tuple(range(THUNK, THUNK+40, 4)),
           "handler": handler.PC, "counter": relocated.PC}
# Every ADRP and unshifted ADD, including unchanged pairs. PC and target
# here are byte offsets in the original image.
PAGES = {
    0x45b88: (1, 0x5c0b0), 0x45b90: (6, 0x5c228), 0x45fe4: (8, 0x4d439),
    0x45ffc: (9, 0x13b10), 0x46008: (8, 0x13b30), 0x46020: (0, 0x50985),
    0x408e8: (1, 0x5d570), 0x214bc: (9, 0x60cd0), 0x214dc: (0, 0x60c00),
    0x2190c: (9, 0x21c30), 0x2191c: (9, 0x13b30), 0x21928: (1, 0x5197d),
}
STRINGS = {
    0x4d439: b"==",
    0x501c5: b"main.rs\0",
    0x50985: b"\x10assertion `left \xc0\x17 right` failed\n  left: \xc0\t\n right: \xc0\0",
    0x5197d: b"\x19aborting due to panic at \xc0\x02:\n\xc0\x01\n\0",
}


def _move(offset):
    return offset + SHIFT if 0x45b78 <= offset <= 0x460a4 or offset in STRINGS else offset


def _pair(pc, reg, target):
    pages = (target >> 12) - (pc >> 12)
    check(-(1 << 20) <= pages < (1 << 20), "page displacement")
    return (0x90000000 | ((pages & 3) << 29) | (((pages >> 2) & 0x7ffff) << 5) | reg,
            0x91000000 | ((target & 4095) << 10) | (reg << 5) | reg)


def _branch(pc, op, dst):
    check((dst-pc) % 4 == 0 and -(1 << 27) <= dst-pc < 1 << 27, "branch displacement")
    return (0x94000000 if op == "bl" else 0x14000000) | (((dst-pc)//4) & 0x3ffffff)


def _canonical(data):
    """Reconstruct only the primary words whose displacement can differ."""
    pairs = {}
    for pc, (reg, dst) in PAGES.items():
        expected = _pair(_move(pc), reg, _move(dst))
        check(struct.unpack_from("<2I", data, _move(pc)) == expected, f"address pair {pc:#x}")
        pairs[pc], pairs[pc+4] = _pair(pc, reg, dst)
    for pc, (op, dst) in {**handler.EDGES, CLOSURE_BL: ("bl", caller.PANIC)}.items():
        if op not in ("b", "bl"):
            continue
        expected = _branch(_move(pc), op, _move(dst))
        check(struct.unpack_from("<I", data, _move(pc))[0] == expected, f"branch {pc:#x}")
        pairs[pc] = _branch(pc, op, dst)

    changed = []
    for name, pcs in REGIONS.items():
        digest = sha256()
        for original in pcs:
            pc = _move(original)
            raw = data[pc:pc+4]
            before = struct.pack("<I", pairs[original]) if original in pairs else raw
            if raw != before:
                changed.append(pc)
            digest.update(before)
        check(digest.hexdigest() == DIGESTS[name], "different "+name)
    return changed


def _constants(image):
    """Check moved bytes, location records, vtables, dyld slots and targets."""
    data = image.data
    for original, value in STRINGS.items():
        where = BASE+_move(original)
        check(image.read(where, len(value)) == value, f"moved constant {original:#x}")
    section = image._section("__DATA_CONST", "__const")
    for addr, values, pointers in (
            (0x5c3a0, (0, 8, 8, BASE+THUNK, BASE+CLOSURE, BASE+CLOSURE), {3, 4, 5}),
            (0x5c0b0, (0, 8, 8, BASE+0x11674), {3}),
            (0x5c228, (BASE+_move(0x501c5), 7, 35+(17 << 32)), {0}),
            (0x5d570, (BASE+0x3ea9c, 32, 8, BASE+0x40948, BASE+0x4097c, BASE+0x40a60),
             {0, 3, 4, 5})):
        check(section.backed and section.addr <= BASE+addr and
              BASE+addr+8*len(values) <= section.addr+section.size and
              section.offset == section.addr-BASE, "constant section")
        for j, expected in enumerate(values):
            loc = BASE+addr+8*j
            check(struct.unpack_from("<Q", data, loc-BASE)[0] == expected and
                  loc not in image.bindings and (loc in image.rebases) == (j in pointers),
                  f"constant slot {loc-BASE:#x}")
            if j in pointers and addr != 0x5c228:
                image.function(expected)
    for target in (0x13b10, 0x13b30, 0x21c30, 0x445c0):
        image.function(BASE+target)
    bss, tls = image._section("__DATA", "__bss"), image._section("__DATA", "__thread_vars")
    check(not bss.backed and bss.addr <= BASE+0x60cd0 <= bss.addr+bss.size-8 and
          BASE+0x60cd0 not in image.patches, "counter object")
    check(tls.backed and tls.addr == BASE+0x60c00 and tls.size == 120 and
          image.bind_names.get(tls.addr) == ("__tlv_bootstrap", 1, 0) and
          tls.addr not in image.rebases and data[tls.offset:tls.offset+8] == bytes(8),
          "resolver slot")


def _handler(data):
    """Replay all 91 original transfers at their grouped PCs and relocated values."""
    regs = dict(mem.SAVED, sp=rt.STACK, x0=rt.STACK+96, x1=rt.STACK+112,
                x30=mem.const(BASE+CLOSURE_BL+4))
    state = mem.State(regs, {}, ())
    stores, loads = handler._transfers()
    depth = reads = writes = 0
    for original, after in zip(handler.PC, (*handler.PC[1:], rt.STOP), strict=True):
        pc = _move(original)
        op = rt.instruction(data, pc)
        if original in handler.EDGES:
            mnemonic, target = handler.EDGES[original]
            check(op.ins.mnemonic == mnemonic and op.ins.operands[-1].imm == BASE+_move(target),
                  "wrong handler edge")
        if original in stores or original in loads:
            write = original in stores
            at, size, *values = (stores if write else loads)[original]
            for j, value in enumerate(values):
                if type(value) is int and value >= BASE:
                    values[j] = BASE+_move(value-BASE)
            handler._accesses(state, op, write, (at, size, *values))
            if write:
                writes += len(values)
            else:
                reads += len(values)
        else:
            check(not op.memory, "extra handler memory")
        rt.equal(rt.step(state, op, -608), BASE+_move(after), "handler successor")
        if op.ins.mnemonic == "bl":
            rt.equal(state.regs["x30"], BASE+pc+4, "handler LR")
        depth = handler.SP.get(original, depth)
        rt.equal(state.regs["sp"], rt.STACK+depth, "handler SP")
    handler._handoff(state)
    check((reads, writes, depth, len(state.memory)) == (8, 53, -608, 418), "handler inventory")
    return state


def _counter(data, initial):
    """Both successors of the relaxed increment, up to the outgoing calls."""
    ops = relocated.extra(data)
    check(len(ops) == 20, "counter word count")
    old, resolve = z.BitVecs("old_count resolver", 64)
    state = initial.fork(z.BoolVal(True))
    nxt = relocated.shared(state, ops[0], 0x60cd0, old, atomic=True)
    rt.equal(nxt, BASE+0x214cc, "atomic continuation")
    high = z.UGE(old, mem.const(1 << 63))
    dest = rt.step(state, ops[1], -608)
    expected = z.If(high, mem.const(BASE+0x21908), mem.const(BASE+0x214d0))
    vector_step._prove("counter predicate", dest == expected)
    for stop, branch in ((False, ops[2:9]), (True, ops[9:])):
        s = state.fork(high if stop else z.Not(high))
        for op in branch:
            pc = op.ins.address-BASE
            if pc == 0x214e4:
                dst = relocated.shared(s, op, 0x60c00, resolve)
            else:
                if pc == 0x21914:
                    handler._accesses(s, op, True, (-560, 8, rt.STACK-584, BASE+0x21c30))
                elif pc == 0x21924:
                    handler._accesses(s, op, True, (-544, 8, rt.STACK-600, BASE+0x13b30))
                else:
                    check(not op.memory, "extra counter memory")
                dst = rt.step(s, op, -608)
            if op is not branch[-1]:
                rt.equal(dst, BASE+pc+4, "counter fallthrough")
        rt.equal(s.regs["sp"], rt.STACK-608, "counter SP")
        rt.equal(s.regs["x18"], mem.SAVED["x18"], "counter x18")
        rt.equal(s.regs["x30"], branch[-1].ins.address+4, "counter link")
        if stop:
            rt.equal(dst, BASE+0x445c0, "diagnostic target")
            rt.equal(s.regs["x1"], BASE+_move(0x5197d), "diagnostic message")
        else:
            rt.equal(dst, resolve, "resolver target")
            for reg, arg in dict(x0=BASE+0x60c00, x8=rt.STACK-368, x19=1, x23=0).items():
                rt.equal(s.regs[reg], arg, "resolver argument")


class _Caller(caller.Caller):
    def panic(self, s, dst):
        # Only this BL moved. Check its actual destination before using
        # the original argument and failed-assertion proof at the same site.
        rt.equal(dst, PANIC, "relocated assertion target")
        super().panic(s, dst-SHIFT)

    def invoke(self, s, site):
        saved = [z.Extract(63, 0, s.regs[f"q{r}"]) for r in range(8, 16)]
        super().invoke(s, site)
        for n, old in enumerate(saved, 8):
            rt.equal(z.Extract(63, 0, s.regs[f"q{n}"]), old, "adapter SIMD preservation")


def _callers(data):
    raw = {name: data[pcs[0]:pcs[-1]+4] for name, pcs in REGIONS.items()
           if name in ("closure", "adapter")}
    sites = driver.read(struct.unpack("<281I", raw["closure"]), CLOSURE, ADAPTER, PANIC)
    code = {name: mem.decode(body, REGIONS[name][0]) for name, body in raw.items()}
    result = _Caller(**code).run()
    check(len(rt.thunk(data)) == 10, "outer thunk")
    calls = [[lo, hi] for _, lo, hi in sites]
    check(calls == result["calls"] == [[lo, min(lo+65535, 1000000)]
                                       for lo in range(0, 1000000, 65535)], "coverage gap")
    actual = Counter((owner, pc, write, size)
                     for owner, pc, _, _, size, write in result["accesses"])
    expected = Counter((owner, pc, a.write, a.size)
                       for owner, body in code.items() for pc, op in enumerate(body) for a in op.memory)
    check(actual == expected and sum(actual.values()) == 146, "caller access inventory")
    return result


def _layout(accesses, depth):
    """Lift the relative call environments to nonwrapping byte intervals.

    Offset zero denotes the deepest scalar frame. The panic frame is
    entered after the adapter has returned, preserving only the closure
    and thunk above it. All writable objects are exclusive.
    """
    check(depth == 448+160+480, "wrong batch depth")
    ledger, outer = depth+160, depth+160+176+32
    frames = ((0, 640), (640, depth), (depth, ledger), (ledger, outer-32), (outer-32, outer))
    check(outer == 1456 and all(0 <= a < b <= outer and (a | b) % 16 == 0 for a, b in frames)
          and ledger >= 608 and outer-ledger+608 == 816, "frame nesting")
    slots = set()
    for owner, _, kind, at, size, write in accesses:
        check(owner in ("closure", "adapter") and type(write) is bool and size in (1, 8, 16)
              and at % size == 0, "caller access shape")
        if kind == "stack":
            low, high = frames[2 if owner == "adapter" else 3]
            check(low <= depth+at and depth+at+size <= high, "caller frame escape")
        elif kind == "output":
            check(owner == "closure" and write and size == 8 and at not in slots, "tuple write")
            slots.add(at)
        elif kind == "capture":
            # The outer pointer's contents were copied to outer-24 by the thunk.
            check(owner == "closure" and not write and (at, size) == (0, 8), "capture read")
        else:
            check(kind == "header" and owner == "adapter" and not write and size == 8 and
                  0 <= at <= 184 and at % 24 in (8, 16), "column header read")
    check(slots == set(range(0, 96, 8)), "tuple transfer")
    sizes = dict(image=(0x84000, 16384), stack=(outer, 16), output=(96, 8),
                 capture=(8, 8), header=(192, 8))
    sizes.update({f"column{j}": (1000000*w, w) for j, w in enumerate(mem.STRIDE)})
    bases = {name: z.Int("origin_"+name) for name in sizes}
    solver = z.Solver()
    solver.set(timeout=30000)
    pairs = []
    for name, (size, align) in sizes.items():
        p = bases[name]
        solver.add(p >= BASE, p % align == 0, p+size <= 1 << 64)
        for other in sizes:
            if other == name:
                break
            if not {other, name}.isdisjoint({"image", "stack", "output"}):
                q, n = bases[other], sizes[other][0]
                solver.add(z.Or(p+size <= q, q+n <= p))
                pairs.append((name, other))
    solver.add(bases["stack"]+outer < 1 << 64)
    solver.push()
    for j, base in enumerate(bases.values()):
        solver.add(base == BASE + j*0x1000000)
    check(solver.check() == z.sat, "impossible caller layout")
    solver.pop()
    bad = []
    byte, row, end, first = z.Ints("byte row end first")
    for a, b in pairs:
        bad.append(z.And(bases[a] <= byte, byte < bases[a]+sizes[a][0],
                         bases[b] <= byte, byte < bases[b]+sizes[b][0]))
    for j, stride in enumerate(mem.STRIDE):
        base = bases[f"column{j}"]
        # Includes the last byte of the last element. The chained valid
        # calls have no empty suffix: first < end <= 1,000,000.
        start = base + first*stride
        p = start + (row-first)*stride
        bad.append(z.And(first >= 0, first <= row, row < end, end <= 1000000,
                         z.Or(start < base, start % stride != 0, p < start,
                              p+stride > base+1000000*stride, p+stride > 1 << 64)))
    sp = bases["stack"]+outer
    bad.append(z.Or(sp % 16 != 0, sp < outer, sp >= 1 << 64, sp-816 < bases["stack"]))
    solver.add(z.Or(*bad))
    check(solver.check() == z.unsat and len(pairs) == 33, "aliased or wrapping caller layout")
    return dict(stack_bytes=outer, panic_bytes=816, batch_bytes=depth, separated_pairs=len(pairs))


def _bind(image, batch):
    text = image.text
    check(text.addr == BASE+text.offset and text.offset == 2104 and
          text.size == 0x49920+SHIFT, "unexpected grouped text")
    check([(name, addr-BASE, size, access, maximum) for name, addr, size, _, _, maximum, access
           in image.segments[1:]] ==
          [("__TEXT", 0, 0x5c000, 5, 5), ("__DATA_CONST", 0x5c000, 0x4000, 3, 3),
           ("__DATA", 0x60000, 0x4000, 3, 3), ("__LINKEDIT", 0x64000, 0x20000, 1, 1)],
          "chain mappings")
    for region, offset, count in (("closure", CLOSURE, 281), ("adapter", ADAPTER, 77),
                                  ("batch", BATCH, 422), ("panic", PANIC, 9)):
        name = integrity.REGIONS[region][0].decode("ascii")
        address, body = image.symbol(name)
        check(address == BASE+offset and len(body) == count*4 and
              image.function(address) == (name, body), "unexpected "+region+" symbol")
    _, thunk = image.function(BASE+THUNK)
    check(len(thunk) == 40, "unexpected thunk boundary")
    for pcs in REGIONS.values():
        for orig in pcs:
            pc = _move(orig)
            check(text.offset <= pc <= text.offset+text.size-4 and
                  all(b <= pc or pc+4 <= a for a, b in image.data_in_code),
                  "outside instruction section")
    check(sha256(batch).hexdigest() == vector_step.BATCH_SHA["chain"], "wrong grouped callee")
    return arm.grouped_frame(image, batch)


def _controls(image, entry, result):
    from copy import copy
    rejected = {}

    def reject(label, action, reason):
        try:
            action()
        except ValueError as exc:
            check(str(exc) == reason, f"unexpected {label} rejection: {exc}")
            rejected[label] = str(exc)
        else:
            raise ValueError(f"accepted {label} edit")

    # Offset/target edits are required to fail before whole-file signature
    # verification, including the page-crossing diagnostic relocation.
    for name, old, delta, reason in (
            ("thunk", THUNK+24, 1, "different thunk"),
            ("ledger", CLOSURE+32, 1, "different closure"),
            ("assertion-call", CLOSURE_BL, 1, "branch 0x34e0"),
            ("batch-call", ADAPTER+71*4, 1, "different adapter"),
            ("panic-call", 0x460a0, 1, "branch 0x460a0"),
            ("moved-page", 0x46020, 1 << 29, "address pair 0x46020"),
            ("counter-message", 0x2192c, 1 << 10, "address pair 0x21928")):
        data = bytearray(image.data)
        at = _move(old)
        struct.pack_into("<I", data, at, struct.unpack_from("<I", data, at)[0] ^ delta)
        reject(name, lambda: _canonical(data), reason)
    for name, offset, reason in (("closure-vtable", 0x5c3b8, "constant slot 0x5c3b8"),
                                 ("location", 0x5c228, "constant slot 0x5c228"),
                                 ("diagnostic", _move(0x5197d), "moved constant 0x5197d")):
        changed = copy(image)
        changed.data = bytearray(image.data)
        changed.data[offset] ^= 1
        reject(name, lambda: _constants(changed), reason)
    changed = copy(image)
    changed.rebases = image.rebases - {BASE+0x5c228}
    reject("location-rebase", lambda: _constants(changed), "constant slot 0x5c228")
    changed = copy(image)
    changed.bind_names = {**image.bind_names, BASE+0x60c00: ("other", 1, 0)}
    reject("resolver", lambda: _constants(changed), "resolver slot")
    for name, pc, mask, reason in (("atomic", 0x214c8, 1 << 16, "unknown atomic operation"),
                                   ("diagnostic-call", 0x21930, 1, "diagnostic target")):
        data = bytearray(image.data)
        struct.pack_into("<I", data, pc, struct.unpack_from("<I", data, pc)[0] ^ mask)
        reject(name, lambda: _counter(bytes(data), entry), reason)
    reject("short-stack", lambda: _layout(result["accesses"], 1088-16), "wrong batch depth")
    extra = [*result["accesses"], ("adapter", 40, "stack", 160, 8, True)]
    reject("outer-write", lambda: _layout(extra, 1088), "caller frame escape")
    return rejected


def audit(image: Path, kind: str, *, mutations=False):
    check(kind == "chain", "expected chain driver")
    data = path_evidence.read_regular(image, 0x100000, "invalid grouped chain image")
    with TemporaryDirectory(prefix="vector-caller-") as tmp:
        p = Path(tmp) / "measure"
        p.write_bytes(data)
        binary = arm.Image(p)
        batch = arm.linked(p)
    depth = _bind(binary, batch)
    changed = _canonical(data)
    _constants(binary)
    op, size, limit, n = integrity.words(data, 2040, 4)
    check((op, size) == (29, 16) and limit+n == len(data), "signature extent")
    integrity.check_signature(data, limit, executable_size=binary.text.size)
    entry = _handler(data)
    _counter(data, entry)
    result = _callers(data)
    layout = _layout(result["accesses"], depth)
    rejected = _controls(binary, entry, result) if mutations else {}
    return dict(kind=kind, image_sha256=sha256(data).hexdigest(), batch_sha256=sha256(batch).hexdigest(),
                reference_sha256=integrity.PRIMARY, changed=changed, driver=result,
                words=sum(map(len, REGIONS.values())), regions={n: len(p) for n, p in REGIONS.items()},
                layout=layout, solver=z.get_version_string(), boundaries=relocated.BOUNDARIES,
                rejected=rejected)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True)
    parser.add_argument("--kind", choices=["chain"], required=True)
    parser.add_argument("--mutations", action="store_true")
    print(json.dumps(audit(**vars(parser.parse_args())), indent=2))

