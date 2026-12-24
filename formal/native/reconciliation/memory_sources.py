"""Project unsimplified symbolic memory arguments into the Lean call language.

Keep the original 64-bit adds and masks, register operands, concatenation
order and the exact originating event for every load result. No memory
address or transferred word is supplied by the retail reference plan.
"""
from collections import Counter
import json
import re

import z3 as z

if __package__:
    from . import decode_bodies as bodies, decode_export, execute_bodies as execution
    from . import sail_correspondence as sc
    from .path_evidence import read_regular, check, digest
else:
    import decode_bodies as bodies
    import decode_export
    import execute_bodies as execution
    import sail_correspondence as sc
    from path_evidence import read_regular, check, digest

TAGS = range(17, 23)
MEMORY = {"Mem_read", "Mem_set", "Mem_read__1", "Mem_set__1"}
OPERANDS = {"ExtendReg", "SP_read", "V_read", "X_read"}
DESCRIPTORS = {"CreateAccDescASIMD", "CreateAccDescGPR"}
CHECKS = {"CheckFPEnabled64", "CheckSPAlignment", "AArch64_SetLSInstructionSyndrome"}
NAMES = {i: name for name, i in decode_export.TARGETS.items() if i in TAGS}


def inputs(archive, sail, snapshot):
    if __package__:
        from . import memory_single, memory_offset, memory_alignment
    else:
        import memory_single, memory_offset, memory_alignment
    raw = read_regular(archive/"arm64/observations.json", 1 << 20, "missing observations")
    check(digest(raw) == bodies.OBSERVATIONS, "changed observation archive")
    evidence = json.loads(raw)
    data = read_regular(sail, 3 << 20, "bad Sail file")
    check(digest(data) == sc.isa_sail.SHA256, "different instruction source")
    text = data.decode("ascii")
    model = sc.hidden_dispatch.model(snapshot)
    spans = sc.vector_hidden.boundaries(model)
    pairs = {}
    for i, name in NAMES.items():
        pair = bodies.extract(text, model, spans, execution.symbol(name))
        check([digest(s.encode()) for s in pair] == evidence["definitions"]["execution"][str(i)],
              "different execution routine")
        pairs[i] = pair
    rows = {i: evidence["execution"][name] for i, name in NAMES.items()}
    requests = [(i, tuple(args)) for _, _, _, _, i, args in evidence["requests"] if i in TAGS]
    check(len(requests) == 323 and len(set(requests)) == 258, "memory census")
    check(sorted(set(requests)) == [(i, tuple(args)) for i in TAGS for args, _, _ in rows[i]],
          "memory request mismatch")
    return (pairs, rows, memory_single.helpers(sail, model, spans),
            memory_offset.helpers(sail, model, spans), memory_alignment.helpers(sail, model, spans))


def nat(n):
    check(type(n) is int and 0 <= n < 2**64, "expected natural")
    return str(n)


def bit(b):
    check(type(b) is bool, "expected Boolean")
    return "true" if b else "false"


def array(items):
    return "["+",".join(items)+"]"


def record(*items):
    return "⟨"+",".join(items)+"⟩"


def kind(x, k):
    return z.is_bv(x) and x.decl().kind() == k


def binary(x, k):
    check(kind(x, k) and x.num_args() == 2, "expected binary operation")
    return x.arg(0), x.arg(1)


def constant(x):
    check(z.is_bv_value(x) and x.size() == 64, "expected literal 64-bit operand")
    return nat(x.as_long())


def check_inputs(tag, args, bits, events):
    """Check the unprojected checks and descriptor against the decoder request.

    Use the request positions, independent of the parameter names recovered by
    either execution reader. Include the operands so a moved check fails too.
    """
    width = args[0]
    extension = tag in (21, 22)
    op, base, hint = args[3:6] if extension else args[1:4]
    simd = tag in (18, 22)
    pair = tag in (17, 18)
    target_index = {17: 8, 18: 7, 19: 9, 20: 9, 21: 11, 22: 8}[tag]
    targets = args[target_index:target_index + (2 if pair else 1)]
    tagged = args[target_index + len(targets)]
    store = op == execution.ENUM["MemOp_STORE"]
    check(store or op == execution.ENUM["MemOp_LOAD"], "unexpected memory operation")
    prefix = []
    if extension:
        prefix.append(("ExtendReg", args[2], args[1], args[7 if simd else 9], 64))
    if simd:
        prefix.extend([("CheckFPEnabled64",), ("CreateAccDescASIMD", op, hint, tagged)])
    else:
        privileged = execution.STATE["PSTATE.EL"] != execution.STATE["EL0"]
        prefix.append(("CreateAccDescGPR", op, hint, privileged, tagged))
    if base == 31:
        prefix.extend([("CheckSPAlignment",), ("SP_read",)])
    else:
        prefix.append(("X_read", base, 64))
    if store:
        prefix.extend(("V_read" if simd else "X_read", t, width) for t in targets)
    if not pair and not simd and not args[-1]:
        signed = False if store else args[target_index-1]
        wide = args[7 if extension else 6] == 64
        prefix.append(("AArch64_SetLSInstructionSyndrome", width//8, signed, targets[0], wide, False))
    if tag == 17:
        prefix.append(("HaveLSE2Ext",))
    for index, expected in enumerate(prefix):
        check(index < len(events) and events[index][0] == expected[0], "wrong input order at "+expected[0])
        for j, (actual, value) in enumerate(zip(events[index][1:], expected[1:], strict=True)):
            execution.equal(actual, value, f"requested {expected[0]} argument {j}")

    check((tag == 17 and bits in ((False,), (True, False), (True, True))) or
          (tag != 17 and not bits), "missing or unexpected memory decisions")
    joint = tag == 17 and bits[0]
    access = ("Mem_set" if store else "Mem_read") + ("__1" if joint else "")
    # A pair load tests endianness after its joint read. A store tests
    # before packing. All other accesses follow immediately.
    expected = [access]*(2 if pair and not joint else 1)
    if joint:
        expected.insert(0 if store else 1, "BigEndian")
    tail = [e[0] for e in events[len(prefix):]]
    check(tail[:len(expected)] == expected and
          all(name in {"SP_set", "X_set", "V_set"} for name in tail[len(expected):]),
          "unexpected memory guard or access order")


class Path:
    def __init__(self, state):
        self.events = state.events
        self.guards = state.guards
        self.accesses = [i for i, e in enumerate(self.events) if e[0] in MEMORY]
        self.used = set()
        self.pc = 0

    def reply(self, x):
        check(kind(x, z.Z3_OP_UNINTERPRETED), "not a helper reply")
        name = re.fullmatch(r"reply_(\d+)", str(x.decl()))
        check(name, "unknown or undefined data dependency")
        j = int(name[1])
        check(0 <= j < self.pc, "noncausal dependency")
        self.used.add(j)
        return j, self.events[j]

    def delta(self, x):
        if z.is_bv_value(x):
            return f"(.imm {constant(x)})"
        _, (name, i, ext, shift, width) = self.reply(x)
        check(name == "ExtendReg" and 0 <= i < 32 and ext == 3 and width == x.size() == 64 and shift in (0, 3),
              "unexpected offset extension")
        return f"(.reg {nat(i)} (2^{nat(shift)}))"

    def address(self, x, split=False):
        check(z.is_bv(x) and x.size() == 64, "address width")
        if split:
            first, step = binary(x, z.Z3_OP_BADD)
            return f"(.plus {self.address(first)} {constant(step)})"
        if kind(x, z.Z3_OP_BAND):
            value, mask = binary(x, z.Z3_OP_BAND)
            check(constant(mask) == str(2**64-1), "invalid address mask")
            return f"(.mask64 {self.address(value)})"
        if kind(x, z.Z3_OP_BADD):
            base, off = binary(x, z.Z3_OP_BADD)
            return f"(.add {self.address(base)} {self.delta(off)})"
        _, e = self.reply(x)
        if e == ("SP_read",):
            return ".sp"
        name, i, width = e
        check(name == "X_read" and width == 64 and i < 31, "bad address source")
        return f"(.x {nat(i)})"

    def source(self, x):
        _, (name, i, w) = self.reply(x)
        check(name in {"X_read", "V_read"} and i < 32 and x.size() == w, "unexpected store data")
        return record(bit(name == "V_read"), nat(i), nat(w))

    def payload(self, x):
        if kind(x, z.Z3_OP_CONCAT):
            hi, lo = binary(x, z.Z3_OP_CONCAT)
            return f"(.concat {self.source(hi)} {self.source(lo)})"
        return f"(.one {self.source(x)})"

    def load(self, x):
        i, e = self.reply(x)
        check(e[0] in {"Mem_read", "Mem_read__1"} and e[2]*8 == x.size(),
              "missing load reply")
        return nat(self.accesses.index(i))

    def sink(self, value):
        if kind(value, z.Z3_OP_EXTRACT):
            hi, lo = value.params()
            return f"(.extract {self.load(value.arg(0))} {nat(hi)} {nat(lo)})"
        if kind(value, z.Z3_OP_ZERO_EXT):
            x = value.arg(0)
            check(value.params() == [value.size()-x.size()], "wrong extension length")
            return f"(.extend {self.load(x)} {nat(x.size())} {nat(value.size())})"
        return f"(.whole {self.load(value)})"

    def route(self, event, descriptor):
        name, addr, width, desc, *args = event
        joint = name.endswith("__1")
        check(self.reply(desc)[0] == descriptor, "wrong memory descriptor")
        simd = self.events[descriptor][0] == "CreateAccDescASIMD"
        # The lower table checks both descriptor kinds at width 8.
        check((joint and not simd and width == 16) or (not joint and
              (width == 8 or (width == 1 and not simd) or (width == 16 and simd))),
              "unsupported access kind")
        if joint:
            check(args.pop(0) is True, "missing pair flag")
        store = name.startswith("Mem_set")
        if store:
            value, = args
            check(value.size() == width*8, "store size")
            data = "some "+self.payload(value)
        else:
            check(not args, "extra memory arguments")
            data = "none"
        return record(self.address(addr, len(self.accesses) == 2), nat(width), bit(joint), data)

    def wire(self, bits):
        check(1 <= len(self.accesses) <= 2 and len(self.guards) == len(bits), "path size")
        routes, sinks, guards = [], [], []
        sp = None
        descriptor = None
        for i, event in enumerate(self.events):
            self.pc = i
            name = event[0]
            check(sp is None, "unexpected event after writeback")
            if name in DESCRIPTORS:
                check(descriptor is None, "multiple descriptors")
                descriptor = i
            elif name in CHECKS or name in OPERANDS:
                check(not routes, "late input")
            elif name in {"HaveLSE2Ext", "BigEndian"}:
                check(z.Bool(f"test_{i}").eq(self.guards[len(guards)]), "changed guard source")
                if name == "BigEndian":
                    check(self.reply(event[1])[0] == descriptor, "unexpected endian test")
                guards.append(name)
            elif name in MEMORY:
                check(not sinks, "late access")
                routes.append(self.route(event, descriptor))
            elif name in {"X_set", "V_set"}:
                _, reg, w, x = event
                check(x.size() == w and reg < 32, "wrong register write width")
                sinks.append(record(bit(name == "V_set"), nat(reg), nat(w), self.sink(x)))
            elif name == "SP_set":
                sp = self.address(event[1])
            else:
                raise ValueError("unknown memory path event "+name)
        check(guards == ["HaveLSE2Ext", "BigEndian"][:len(bits)] and len(bits) <= 2,
              "unexpected decision tree")
        check(all(j in self.used for j, e in enumerate(self.events)
                  if e[0] in OPERANDS or e[0].startswith("Mem_read")), "unused read")
        return record(array(routes), array(sinks), "some "+sp if sp else "none")


def project(i, pair, args):
    all_paths = {}
    def capture(bits, left, right):
        check(bits not in all_paths, "duplicate path")
        for state in (left, right):
            check_inputs(i, args, bits, state.events)
        all_paths[bits] = tuple(Path(state).wire(bits) for state in (left, right))

    count, events = execution.compare(pair, NAMES[i], args, emit=capture)
    choices = []
    for c in (False, True):
        if set(all_paths) == {()}:
            choices.append(record(all_paths[()][c], "none"))
        else:
            check(set(all_paths) == {(False,), (True, False), (True, True)}, "not the LSE2 tree")
            lo, hi = all_paths[True, False][c], all_paths[True, True][c]
            choices.append(record(all_paths[False,][c], f"some ({lo},{hi})"))
    return record(*choices), count, events


def generate(pairs, rows):
    lines = ["import MemoryCalls", "namespace NiuePay.MemoryCalls.Observed",
             "set_option maxRecDepth 32768", "set_option maxHeartbeats 120000000"]
    event_counts = Counter()
    branches = Counter()
    for i in TAGS:
        entries = []
        for j, (args, count, hist) in enumerate(rows[i]):
            value, actual, events = project(i, pairs[i], args)
            check(actual == count and dict(events) == hist, "changed execution path")
            branches[i] += count
            event_counts.update(events)
            lines.append(f"private def p{i}_{j} : Paths := "+value)
            entries.append("("+array(map(nat, args))+f",p{i}_{j})")
        lines.append(f"def rows{i} : List (List Nat × Paths) := [\n  "+",\n  ".join(entries)+"]")
    check(sum(branches.values()) == 464, "path census")
    lines += ["def rows : Nat → List (List Nat × Paths)"]
    lines += [f"  | {i} => rows{i}" for i in TAGS]
    lines += ["  | _ => []", "end NiuePay.MemoryCalls.Observed", ""]
    return "\n".join(lines), dict(branches), dict(event_counts)
