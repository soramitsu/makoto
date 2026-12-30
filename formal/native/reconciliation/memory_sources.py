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
    from . import decode_bodies as bodies, execute_bodies as execution
    from . import isa_crosscheck, vector_sail
else:
    import decode_bodies as bodies
    import execute_bodies as execution
    import isa_crosscheck, vector_sail

from core_binding import read_regular, check, digest

TAGS = range(17, 23)
MEMORY = {"Mem_read", "Mem_set", "Mem_read__1", "Mem_set__1"}
OPERANDS = {"ExtendReg", "SP_read", "V_read", "X_read"}
DESCRIPTORS = {"CreateAccDescASIMD", "CreateAccDescGPR"}
CHECKS = {"CheckFPEnabled64", "CheckSPAlignment", "AArch64_SetLSInstructionSyndrome"}
NAMES = {i: name for name, i in bodies.TARGETS.items() if i in TAGS}


HELPERS = "reconciliation/memory_helpers"


def helper_sources(sail, model, spans):
    """Pair native Sail extractions with the independently indexed C spans."""
    base = read_regular(sail.parent/"v8_base.sail", 6 << 20, "missing base helpers")
    builtins = read_regular(sail.parent/"builtins.sail", 1 << 20, "missing builtins")
    prelude = read_regular(sail.parent/"prelude.sail", 1 << 20, "missing prelude")
    sources = json.loads(bodies.run_checker(HELPERS, ["sources"], [base, builtins, prelude]))

    def pairs(group):
        out = {}
        for name, text in sources.pop(group).items():
            start, end = spans[("z"+name).encode()]
            out[name] = text, model[start:end].decode("ascii")
        return out

    return pairs("offsets"), pairs("alignment"), sources


def project_helpers(mode, pairs):
    """Pass the shared restricted syntax trees to the native interpreter."""
    if __package__:
        from . import memory_single
    else:
        import memory_single
    trees = [[name, memory_single.parse(sail, False, name) if sail is not None else None,
              memory_single.parse(c, True, name)] for name, (sail, c) in pairs.items()]
    return bodies.run_checker(HELPERS, [mode], [bodies.encoded(trees)]).decode()


def inputs(archive, sail, snapshot):
    if __package__:
        from . import memory_single
    else:
        import memory_single
    raw = read_regular(archive/"arm64/observations.json", 1 << 20, "missing observations")
    check(digest(raw) == bodies.OBSERVATIONS, "changed observation archive")
    evidence = json.loads(raw)
    data = read_regular(sail, 3 << 20, "bad Sail file")
    check(digest(data) == isa_crosscheck.SAIL_SHA256, "different instruction source")
    text = data.decode("ascii")
    model = vector_sail.model(snapshot)
    spans = vector_sail.boundaries(model)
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
    return (pairs, rows, memory_single.helpers(sail, model, spans), *helper_sources(sail, model, spans))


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


def _edited(table, name, c, text):
    pair = list(table[name])
    pair[c] = text
    return table | {name: pair}


def _diagnostic(test, *inputs):
    try:
        test(*inputs)
    except ValueError as error:
        return str(error)
    return ""


def control_observations(pairs, rows, helpers, offsets, align):
    """Run independent symbolic observations for the native mutation schedule."""
    if __package__:
        from . import memory_single as inner
    else:
        import memory_single as inner

    def native(mode, data):
        return json.loads(bodies.run_checker("reconciliation/memory_challenges", [mode],
                                            [requests, bodies.canonical(data)]))

    requests = bodies.canonical({tag: [a for a, _, _ in row] for tag, row in rows.items()})
    sources = {str(k): v for k, v in pairs.items()} | helpers | offsets | align
    coordinated, outer, probes, aux = native("plan", sources)
    observations = []
    for tag, args, sail, c in coordinated:
        bad = project(tag, (sail, c), args)
        observations.append((tag, args, project(tag, pairs[tag], args), bad))
    for tag, args, sail, c in outer:
        observations.append(_diagnostic(project, tag, (sail, c), args))
    for name, c, params, text in probes:
        baseline = inner.Case(helpers, c, *params).program()
        altered = _edited(helpers, name, c, text)
        try:
            actual = inner.Case(altered, c, *params).program()
        except ValueError as error:
            observations.append(str(error))
        else:
            observations.append((baseline, actual))
    for mode, name, c, text in aux:
        table = {"offsets": offsets, "alignment": align}[mode]
        observations.append(_diagnostic(project_helpers, mode, _edited(table, name, c, text)))
    return native("check", observations)


def _observer(mode, folder):
    """Provide source trees and Z3 results to the memory proof launchers."""
    import struct
    from pathlib import Path
    if __package__:
        from . import memory_single as inner
    else:
        import memory_single as inner

    def load(key):
        return json.loads((folder/key).read_bytes())

    def emit(key, value):
        with (folder/key).open("xb") as out:
            out.write(bodies.canonical(value))

    if mode == "--memory-projection":
        args = load("options")
        pairs, rows, helpers, offsets, align, pins = inputs(
            Path(args["archive"]), Path(args["sail"]), Path(args["snapshot"]))
        offset_programs = project_helpers("offsets", offsets)
        predicates = int(project_helpers("alignment", align))
        print(f"Projected 128 UXTX cases and {predicates} alignment cases.", flush=True)
        programs, branches, hist = generate(pairs, rows)
        print(f"Projected {sum(map(len, rows.values()))} memory requests and "
              f"{sum(branches.values())} paths on each side.", flush=True)
        parts, lengths, total = inner.generate(helpers)
        print(f"Projected {total} symbolic helper cases through MemSingle.", flush=True)
        controls, coordinated, rejected = control_observations(pairs, rows, helpers, offsets, align)
        print(f"Rejected {len(rejected)} one-sided edits. Generated {len(coordinated)} coordinated "
              "changed-input challenges for Lean.", flush=True)
        emit("modules", {"MemoryCallsObserved": programs, "MemoryCallsPartRows": parts,
                         "MemoryCallsOffsets": offset_programs, "MemoryCallsControls": controls})
        emit("terms", helpers | offsets | align)
        emit("observations", {
            "z3": z.get_version_string(), "instrs64_sha256": isa_crosscheck.SAIL_SHA256,
            "v8_base_sha256": bodies.BASE_SHA256, "armv9_c_sha256": vector_sail.MODEL,
            "snapshot_sha256": vector_sail.SNAPSHOT, "observations_sha256": bodies.OBSERVATIONS,
            "requests": {i: len(rs) for i, rs in rows.items()}, "normal_paths_per_side": branches,
            "event_histogram_per_side": hist, "inner_projection_cases_total": total,
            "inner_partition_length_frequency": lengths, "alignment_cases": predicates, **pins,
            "one_sided_rejections": rejected, "coordinated_mutations": coordinated})
        return

    if mode == "--guard-inputs":
        archive, sail, snapshot = map(Path, load("options"))
        pairs, rows, helpers, _, _, _ = inputs(archive, sail, snapshot)
        generate(pairs, rows)
        base = read_regular(sail.parent/"v8_base.sail", 6 << 20, "missing base helpers")
        check(digest(base) == bodies.BASE_SHA256, "changed base helpers")
        model = vector_sail.model(snapshot)
        profiles = inner.profile_sources(base.decode("ascii"), model, vector_sail.boundaries(model))
        emit("sources", {str(tag): pair for tag, pair in pairs.items()} | helpers | profiles)
        emit("rows", {tag: [a for a, _, _ in cases] for tag, cases in rows.items()})
        emit("requests", [row[0] for row in rows[20]])
        return

    check(mode == "--guard-observations", "unknown memory observation")
    rows, sources = load("rows"), load("sources")
    outer, probes, changes = load("plan")
    diagnostics = []
    for tag, index, sail, c in outer:
        args = rows[str(tag)][index]
        # A coordinated edit must still pass the independent pairwise comparison.
        execution.compare((sail, c), NAMES[tag], args)
        diagnostics.append(_diagnostic(project, tag, (sail, c), args))

    partitions = []
    for row in struct.iter_unpack("<??B??B????", (folder/"cases").read_bytes()):
        params, baseline = row[:-1], row[-1]
        actual = inner.Case(sources, *params, enforced=True).program()
        reference = inner.Case(sources, *params).program() if baseline else None
        partitions.append((actual, reference))
    for name, params, enforced, text in probes:
        case = inner.Case(_edited(sources, name, params[0], text), *params, enforced=enforced)
        diagnostics.append(_diagnostic(case.program))
    for name, c, text in changes:
        diagnostics.append(_diagnostic(inner.check_profile, _edited(sources, name, c, text)))
    emit("diagnostics", diagnostics)
    emit("partitions", partitions)


if __name__ == "__main__":
    from pathlib import Path
    import sys
    check(len(sys.argv) == 3, "expected observation mode and directory")
    _observer(sys.argv[1], Path(sys.argv[2]))
