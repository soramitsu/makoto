"""Lift the checked access offsets to the full million-row object layout.

The contract is conditional on the host supplying valid resident RAM
and exclusive writable objects. Use the unslid image in the private
prefix and allow any aligned slide under the shared counter contract.
All arithmetic here is over mathematical integers. The separate 65-bit
lemmas in isa_checks/src/spans.mkt establish agreement with the actual register widths.
"""
from collections import Counter
from itertools import combinations
import z3 as z

if __package__:
    from . import isa_memory as mem, isa_runtime
else:
    import isa_memory as mem
    import isa_runtime

check = mem.check
ROWS = 1_000_000
LIMIT = 1 << 64
BASE = isa_runtime.BASE
# Size in bytes, required base alignment. The 16-byte selector loads
# use byte-aligned normal memory and may straddle a page boundary.
OBJECTS = {"image": (0x84000, 16384), "stack": (912, 16), "capture": (8, 8),
           "header": (192, 8), "output": (96, 8),
           **{f"column{i}": (ROWS*w, w) for i,w in enumerate(mem.STRIDE)}}
WRITABLE = {"stack", "output"}
BATCH_SP = mem.FRAME
ADAPTER_SP = BATCH_SP + 160
CLOSURE_SP = ADAPTER_SP + 176
OUTER_SP = CLOSURE_SP + 32


def inside(lo, hi, at, width, why):
    check(type(at) is int and type(width) is int and width > 0 and
          lo <= at and at+width <= hi, why)


def footprints(safety):
    calls = safety["caller"]["calls"]
    check(calls == [[i, min(i+65535, ROWS)] for i in range(0, ROWS, 65535)], "call ranges")
    spans = []
    slots = set()

    def record(name, lo, end, write):
        check(name in OBJECTS and 0 <= lo < end <= OBJECTS[name][0], "object escape")
        check(not write or name in WRITABLE, "write outside private objects")
        spans.append((name, lo, end, write))

    # Read the outer pointer and store the inner capture inside the
    # 32-byte caller-owned frame. The thunk and handler interpreters
    # bound every private transfer to the corresponding live frame.
    record("capture", 0, 8, False)
    record("stack", CLOSURE_SP, OUTER_SP, True)
    record("stack", ADAPTER_SP-608, ADAPTER_SP, True)
    for owner, pc, kind, at, size, write in safety["caller"]["accesses"]:
        check(type(write) is bool and owner in ("adapter", "closure"), "bad caller event")
        if kind == "stack":
            lo, hi = (0,160) if owner == "adapter" else (160,336)
            inside(lo, hi, at, size, "private stack escape")
            check(at % size == 0, "caller alignment")
            record("stack", BATCH_SP+at, BATCH_SP+at+size, write)
        elif kind == "capture":
            check(owner == "closure" and (at, size, write) == (0, 8, False), "capture access")
            record("stack", OUTER_SP-24, OUTER_SP-16, False)
        elif kind == "output":
            check(owner == "closure" and write and size == 8 and at % 8 == 0 and
                  at not in slots, "output overlap")
            slots.add(at)
            record("output", at, at+size, write)
        else:
            check(kind == "header" and owner == "adapter" and at % 24 in (8,16)
                  and size == 8 and not write, "header access")
            record("header", at, at+size, False)
    check(slots == set(range(0,96,8)), "partial result")
    for lo, hi in calls:
        for pc, kind, at, size in safety["batch"]["accesses"]:
            if kind in ("load", "store"):
                if at < 0:
                    inside(-BATCH_SP, 0, at, size, "batch frame escape")
                elif at >= 160:
                    inside(160, 256, at, size, "ledger escape")
                else:
                    check(kind == "load" and (at == 0 or 16 <= at < 144) and size == 8,
                          "descriptor write or gap")
                check(at % size == 0, "batch alignment")
                record("stack", BATCH_SP+at, BATCH_SP+at+size, kind == "store")
            elif at == "cursor":
                check(kind in {f"column{j}" for j in range(8)}
                      and size == mem.STRIDE[int(kind[-1])], "column stride")
                record(kind, lo*size, hi*size, False)
            else:
                check(kind == "column0" and hi-lo >= 1024, "unguarded selector")
                inside(0, 257, at, size, "selector escape")
                record(kind, lo+at, lo+at+size, False)
    return spans


def addresses(spans, *, shared=False):
    # A generic byte at any legal offset. Check separation from the
    # image and all read-only objects for each possible destination.
    intervals = {k: (z.Int("origin_"+k), n) for k,(n,_) in OBJECTS.items()}
    conditions = []
    for name, (base,size) in intervals.items():
        conditions.extend([base >= BASE, base+size <= LIMIT, base % OBJECTS[name][1] == 0])
    if not shared:
        conditions.append(intervals["image"][0] == BASE)
    # In the extended contract the image can slide and contains the
    # writable panic counter. Require host objects outside the image.
    exclusive = WRITABLE | {"image"} if shared else WRITABLE
    conditions.append(intervals["stack"][0]+OUTER_SP < LIMIT)
    separated = []
    for a,b in combinations(intervals, 2):
        if a not in exclusive and b not in exclusive:
            continue
        x,n = intervals[a]
        y,m = intervals[b]
        conditions.append(z.Or(x+n <= y, y+m <= x))
        separated.append((a,b))
    # Show the premises admit an actual aligned layout. Concretization
    # is used only for this satisfiability test.
    solver = z.Solver()
    solver.set(timeout=30000)
    solver.add(*conditions)
    solver.push()
    for i, (base, _) in enumerate(intervals.values()):
        solver.add(base == BASE + i*0x1000000 + (16384 if shared else 0))
    check(solver.check() == z.sat, "impossible object contract")
    solver.pop()
    counts = Counter()
    hulls = {}
    for name, lo, hi, write in spans:
        check(not write or name in WRITABLE, "read-only destination")
        counts[name] += 1
        a,b = hulls.get(name, (lo,hi))
        hulls[name] = min(a,lo), max(b,hi)
    check(set(hulls) == set(OBJECTS)-{"image"}, "uncovered objects")
    for name,(lo,hi) in hulls.items():
        base,n = intervals[name]
        i = z.Int("access_offset")
        solver.push()
        solver.add(i >= lo, i < hi)
        solver.add(z.Or(base+i < base, base+i >= base+n, base+i >= LIMIT))
        check(solver.check() == z.unsat, "wrapped or out-of-range byte")
        solver.pop()
    for a,b in separated:
        x,n = intervals[a]
        y,m = intervals[b]
        p = z.Int("byte_address")
        solver.push()
        solver.add(x <= p, p < x+n, y <= p, p < y+m)
        check(solver.check() == z.unsat, "writable alias")
        solver.pop()
    result = dict(events=counts, hulls=hulls, separated_pairs=len(separated),
                  stack_bytes=OUTER_SP, panic_bytes=OUTER_SP-ADAPTER_SP+608)
    if shared:
        image, _ = intervals["image"]
        counter, tls = image+0x60cd0, image+0x60c00
        solver.push()
        solver.add(z.Or(counter % 8 != 0, tls % 8 != 0, tls+8 > counter,
                        tls < image+0x60c00, tls+8 > image+0x60c00+120,
                        counter < image+0x60cc0, counter+8 > image+0x60cc0+152,
                        counter+8 > LIMIT))
        check(solver.check() == z.unsat, "invalid counter or TLV slot")
        solver.pop()
        result.update(counter=0x60cd0, resolver_slot=0x60c00, image_alignment=16384)
    return result


def transfer_inventory(safety, image):
    """Match access records to every memory operand at the same linked PC.

    Both halves of a paired transfer count. Dynamic order is checked by
    the instruction model. The offset inventory is a set of access sites.
    """
    return check_operands(safety, *isa_runtime.cross.image(image))


def check_operands(safety, digest, code):
    cross = isa_runtime.cross
    check(digest == safety["image_sha256"], "different access image")
    expected = Counter()
    for name, body in code.items():
        effects = cross.decode(body, cross.BASE+cross.REGIONS[name][0])
        for pc, op in enumerate(effects):
            for access in op.memory:
                expected[name, pc, access.write, access.size] += 1
    observed = Counter()
    for owner, pc, kind, at, size, write in safety["caller"]["accesses"]:
        observed[owner, pc, write, size] += 1
    for pc, kind, at, size in safety["batch"]["accesses"]:
        observed["batch", pc, kind == "store", size] += 1
    check(observed == expected, "missing or changed memory operand")
    return dict(words=len({(name, pc) for name,pc,_,_ in expected}),
                loads=sum(n for (_,_,write,_), n in expected.items() if not write),
                stores=sum(n for (_,_,write,_), n in expected.items() if write))


class Reader:
    """Return observations of the actual layout, runtime and Sail models."""

    def observe(self, command, *args):
        from pathlib import Path
        import struct
        from tempfile import TemporaryDirectory
        rt = isa_runtime
        if command == "layout":
            return OUTER_SP, OUTER_SP - ADAPTER_SP + 608, ROWS - args[0] * args[1]
        if command == "footprints":
            return footprints(dict(caller=dict(calls=args[0])))
        if command == "addresses":
            spans = [(k, 0, size, k in WRITABLE) for k, (size, _) in OBJECTS.items() if k != "image"]
            return addresses(spans + args[1], shared=args[0])["separated_pairs"]
        if command == "sail":
            with TemporaryDirectory() as folder:
                path = Path(folder) / "instrs64.sail"
                path.write_text(args[0])
                return rt.cross.compare_sail(path, {})
        if command == "extract":
            return rt.cross.sail_query("extract", dict(clause=args[:-1], word=args[-1],
                                                       spellings=rt.cross.spellings()))
        raw = struct.pack("<I", int(args[0], 16))
        if command == "inventory":
            report = dict(image_sha256="test", batch=dict(accesses=args[1]), caller=dict(accesses=[]))
            return check_operands(report, "test", {"batch": raw})
        op, = rt.cross.decode(raw, 0x1000)
        if command == "ext":
            parts = dict(zip(("Q", "imm4", "Rd", "Rn", "Rm"), args[1:], strict=True))
            return rt.cross.compare_ext(op, parts)
        if command == "load":
            state = rt.mem.State(dict(x0=rt.STACK + args[1], sp=rt.STACK), {}, ())
            return rt.step(state, op, args[2])
        raise ValueError("unknown architecture request")


def audit(safety, image):
    check(OUTER_SP == OBJECTS["stack"][0] == 912 and ADAPTER_SP >= 608, "stack extent")
    check(len(safety["batch"]["accesses"]) == 208 and len(safety["caller"]["accesses"]) == 146,
          "different access inventory")
    return dict(addresses(footprints(safety)), operands=transfer_inventory(safety, image))
