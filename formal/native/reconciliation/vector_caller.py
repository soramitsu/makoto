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
import sys
from tempfile import TemporaryDirectory

import z3 as z

if __package__:
    from . import arm
    from . import isa_caller as caller, isa_memory as mem, isa_relocated as relocated
    from . import isa_runtime as rt, vector_step
else:
    import arm
    import isa_caller as caller
    import isa_memory as mem
    import isa_relocated as relocated
    import isa_runtime as rt
    import vector_step

import core_binding

from core_binding import encoded, run_checker

check, BASE = mem.check, rt.BASE
CLOSURE, ADAPTER, BATCH, THUNK = caller.CLOSURE, caller.ADAPTER, mem.BATCH, rt.THUNK
SHIFT = 0xf00
PANIC = caller.PANIC + SHIFT
CLOSURE_BL = CLOSURE + 280*4
CHECKS = "reconciliation/vector_checks"
STRINGS = {
    0x4d439: b"==",
    0x501c5: b"main.rs\0",
    0x50985: b"\x10assertion `left \xc0\x17 right` failed\n  left: \xc0\t\n right: \xc0\0",
    0x5197d: b"\x19aborting due to panic at \xc0\x02:\n\xc0\x01\n\0",
}


def _move(offset):
    return offset + SHIFT if 0x45b78 <= offset <= 0x460a4 or offset in STRINGS else offset


def _canonical(data):
    return json.loads(run_checker(CHECKS, ["canonical"], [data]))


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
    return rt.relocated_handler(data, _move)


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
                    rt.check_transfers(s, op, True, (-560, 8, rt.STACK-584, BASE+0x21c30))
                elif pc == 0x21924:
                    rt.check_transfers(s, op, True, (-544, 8, rt.STACK-600, BASE+0x13b30))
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
    regions = _plan(data)["regions"]
    raw = {name: data[pcs[0]:pcs[-1]+4] for name, pcs in regions.items()
           if name in ("closure", "adapter")}
    sites = arm.timing_calls(raw["closure"], CLOSURE, ADAPTER, PANIC)
    code = {name: mem.decode(body, regions[name][0]) for name, body in raw.items()}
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
    outer, panic, depth = json.loads(run_checker(CHECKS, ["layout"], [encoded(accesses)],
                                                trailing=[str(depth)]))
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
    bad.append(z.Or(sp % 16 != 0, sp < outer, sp >= 1 << 64, sp-panic < bases["stack"]))
    solver.add(z.Or(*bad))
    check(solver.check() == z.unsat and len(pairs) == 33, "aliased or wrapping caller layout")
    return dict(stack_bytes=outer, panic_bytes=panic, batch_bytes=depth, separated_pairs=len(pairs))


def _bind(image, batch):
    index = run_checker("image", ["index"], [image.data])
    run_checker(CHECKS, ["link-layout"], [image.data, index])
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


def _caller_image(image, kind):
    check(kind == "chain", "expected chain driver")
    data = core_binding.read_regular(image, 0x100000, "invalid grouped chain image")
    with TemporaryDirectory(prefix="vector-caller-") as tmp:
        p = Path(tmp) / "measure"
        p.write_bytes(data)
        binary = arm.Image(p)
        batch = arm.linked(p)
    depth = _bind(binary, batch)
    changed = _canonical(data)
    _constants(binary)
    arm.run_checker("reconciliation/image_fields", ["caller", str(binary.text.size)], [data])
    links = Path(__file__).with_name("image_fields")/"links.sha256"
    pins = json.loads(run_checker("reconciliation/image_fields", ["pins", links], ()))
    return data, batch, binary, depth, changed, pins


def _sleigh():
    if __package__:
        from . import isa_sleigh
    else:
        import isa_sleigh
    return isa_sleigh


def _plan(data):
    return json.loads(run_checker(CHECKS, ["caller-plan"], [data]))


def _fetch(data):
    plan = _plan(data)
    regions = {name:[rt.instruction(data, pc) for pc in pcs]
               for name, pcs in plan["regions"].items()}
    observed = [[ins.address, ins.size, len(ins.bytes), int.from_bytes(ins.bytes, "little"),
                 ins.mnemonic] for ops in regions.values() for ins in (e.ins for e in ops)]
    spellings = Path(__file__).with_name("sail_masks")/"spellings.json"
    request = run_checker(CHECKS, ["caller-fetch"], [data, encoded(observed), spellings.read_bytes()])
    return regions, plan["jobs"], request


def instruction_regions(data):
    return _fetch(data)[0]


def _observe_isa(data, sail, proof, cadical):
    """Run the independent state model and prove each requested disjunction."""
    from importlib.metadata import version
    regions, jobs, request = _fetch(data)
    raw = core_binding.read_regular(sail, 3*1024*1024, "invalid Sail file")
    decoded = run_checker("reconciliation/sail_masks", ["decode"], [raw, request])
    run_checker(CHECKS, ["caller-masks"], [decoded])
    sl = _sleigh()
    model = sl.Model()
    if cadical:
        proof.mkdir()
    check(proof.is_dir() and not proof.is_symlink(), "invalid proof directory")
    effects = [op for ops in regions.values() for op in ops]
    costs, receipts = [], {}
    for label, start, end in jobs:
        pending = []
        for op in effects[start:end]:
            costs.append(sl.compare(model, bytes(op.ins.bytes), op, pending))
        check(len(pending) == end-start, "missing caller counterexample")
        cnf = sl.Circuit().dimacs(z.Or(*pending))
        receipts[label] = core_binding.certify(cnf, proof/label, cadical, 600)
    core_binding.inventory(proof, set(receipts))
    return dict(model=dict(language=sl.LANGUAGE, sla=sl.SLA, pspec=sl.PSPEC),
                decoded=json.loads(decoded), costs=costs, certificates=receipts,
                versions={k:version(k) for k in ("pypcode", "capstone", "z3-solver")})


def audit_isa(image, kind, sail, proof, cadical=None):
    """Check sequential effects, including both LDADD events. Atomicity remains open."""
    data, batch, *_ = _caller_image(image, kind)
    observed = _observe_isa(data, sail, proof, cadical)
    return json.loads(run_checker(CHECKS, ["caller-report"],
                                  [data, batch, json.dumps(observed).encode()]))


def audit(image: Path, kind: str, *, mutations=False):
    data, batch, binary, depth, changed, pins = _caller_image(image, kind)
    entry = _handler(data)
    _counter(data, entry)
    result = _callers(data)
    layout = _layout(result["accesses"], depth)
    rejected = _controls(binary, entry, result) if mutations else {}
    regions = _plan(data)["regions"]
    return dict(kind=kind, image_sha256=sha256(data).hexdigest(), batch_sha256=sha256(batch).hexdigest(),
                reference_sha256=pins[0]["chain"], changed=changed, driver=result,
                words=sum(map(len, regions.values())), regions={n: len(p) for n, p in regions.items()},
                layout=layout, solver=z.get_version_string(), boundaries=relocated.BOUNDARIES,
                rejected=rejected)


class Reader:
    """Observe Makoto requests on the original sparse grouped chain."""

    def __init__(self):
        import gzip
        fixture = Path(__file__).with_name("vector_checks") / "fixtures/caller.gz"
        self.data = gzip.decompress(fixture.read_bytes())
        self.sl = _sleigh()
        self.model = self.sl.Model()
        self.entry = _handler(self.data)
        self.driver = _callers(self.data)

    def observe(self, op, *args):
        accesses = self.driver["accesses"]
        if op == "callers":
            layout = _layout(accesses, 1088)
            calls = self.driver["calls"]
            return [self.driver[key] for key in ("words", "guard_paths", "failure_edges", "success")] + [
                len(calls), calls[-1], len(accesses), *layout.values()]
        if op == "depth":
            return _layout(accesses, args[0])
        if op == "outer":
            return _layout([*accesses, ("adapter", args[0], "stack", args[1], 8, True)], 1088)
        if op == "boundary":
            return _counter(self.data, self.entry)
        if op == "input":
            with TemporaryDirectory() as tmp:
                path = Path(tmp) / "measure"
                path.write_bytes(bytes(args[0]))
                return audit(path, args[1])
        pc, mask = args
        raw = self.data[pc:pc+4]
        word = (int.from_bytes(raw, "little") ^ mask).to_bytes(4, "little")
        if op == "sleigh":
            effect = rt.instruction(self.data, pc)
            self.sl.compare(self.model, raw, effect)
            try:
                self.sl.compare(self.model, word, effect)
            except self.sl.Difference:
                return "Difference"
            return None
        changed = self.data[:pc] + word + self.data[pc+4:]
        if op == "counter":
            return _counter(changed, self.entry)
        if op == "handler":
            return _handler(changed)
        raise ValueError("unknown caller control")


if __name__ == "__main__":
    if sys.argv[1:] == ["--controls"]:
        if __package__:
            from .vector_step import path_cases
        else:
            from vector_step import path_cases
        print(path_cases("caller", Reader().observe))
        raise SystemExit
    if "--isa" in sys.argv[1:]:
        parser = argparse.ArgumentParser(description=audit_isa.__doc__)
        parser.add_argument("--isa", action="store_true", required=True)
        for name in ("image", "sail", "proof"):
            parser.add_argument("--"+name, type=Path, required=True)
        parser.add_argument("--kind", choices=["chain"], default="chain")
        parser.add_argument("--cadical", type=Path, help="generate and replay new certificates")
        args = parser.parse_args()
        print(json.dumps(audit_isa(args.image, args.kind, args.sail, args.proof, args.cadical), indent=2))
        raise SystemExit
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path, required=True)
    parser.add_argument("--kind", choices=["chain"], required=True)
    parser.add_argument("--mutations", action="store_true")
    print(json.dumps(audit(**vars(parser.parse_args())), indent=2))
