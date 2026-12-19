"""Static arithmetic dependencies in the textual AIR printed by metal-opt.

Depth counts unit-cost arithmetic instructions on a longest local SSA chain.
A vector operation costs one, including a shuffle. Casts, address calculations,
loads and unmodeled calls propagate operand depth at zero cost. No memory or
control dependencies, loop repetitions or call-site expansion are modeled.
These statistics describe compiler IR. They cannot measure GPU cycles, actual
instruction order, register allocation or spills.
"""

from collections import Counter
from itertools import accumulate
from pathlib import Path
import re
import subprocess

if __package__:
    from . import air
else:
    import air


_VALUE = re.compile(r"%" + air._NAME)
_ARITHMETIC = frozenset("""
    add sub mul udiv sdiv urem srem fneg fadd fsub fmul fdiv frem
    shl lshr ashr and or xor icmp fcmp select shufflevector
""".split())
_INTRINSIC = re.compile(
    r"^(?:llvm|air)\.(?:fshl|fshr|bswap|bitreverse|ctlz|cttz|ctpop|"
    r"fma|fmuladd|fabs|sqrt|abs|min|max|smin|smax|umin|umax)(?=\.|$)")


def _function(body, pending, sensitivity=None):
    # Work in printed order. References to later definitions (typically phi
    # backedges) are counted and omitted from both depth and live intervals.
    destinations = [air._INSTRUCTION.match(line)[1] for _, line in body]
    defined = {dst: i for i, dst in enumerate(destinations) if dst}
    last_use = {}
    depth, parent, cost = {}, {}, {}
    with_lanes, free_shuffles = {}, {}
    ops, critical_ops = Counter(), Counter()
    forward_refs = adjacent = 0
    recent = set()
    for i, (op, line) in enumerate(body):
        dst = destinations[i]
        operands = []
        for src in _VALUE.findall(line[air._INSTRUCTION.match(line).end():]):
            if src in depth:
                operands.append(src)
                last_use[src] = i
            elif src in defined:
                forward_refs += 1

        unit = op if op in _ARITHMETIC else None
        if op in ("call", "invoke", "callbr"):
            callee = air._CALLEE.search(line)
            if callee:
                name = callee[1].strip('"')
                pending.append(name)
                intrinsic = _INTRINSIC.match(name)
                if intrinsic:
                    unit = intrinsic[0]
                if sensitivity is not None:
                    if name in ("llvm.fshl.i32", "llvm.fshr.i32"):
                        sensitivity["funnel32"] += 1
                    elif name in ("llvm.fshl.i64", "llvm.fshr.i64"):
                        sensitivity["funnel64"] += 1

        if not dst:
            continue
        source = max(operands, key=depth.get, default=None)
        parent[dst] = source
        depth[dst] = depth.get(source, 0) + int(bool(unit))
        if sensitivity is not None:
            # The longest path may change with the cost model. Recompute
            # both predecessor maxima instead of rescoring one saved path.
            extract, insert = op == "extractelement", op == "insertelement"
            sensitivity["extracts"] += extract
            sensitivity["inserts"] += insert
            with_lanes[dst] = (max(map(with_lanes.get, operands), default=0)
                               + int(bool(unit) or extract or insert))
            free_shuffles[dst] = (max(map(free_shuffles.get, operands), default=0)
                                  + int(bool(unit) and op != "shufflevector"))
        # Track the immediately preceding arithmetic result through zero-cost
        # instructions. Reordering independent operations can change adjacency
        # even when the longest chain stays the same.
        dependent = not recent.isdisjoint(operands)
        if unit:
            cost[dst] = unit
            ops[unit] += 1
            adjacent += dependent
            recent = {dst}
        elif dependent:
            recent.add(dst)

    if sensitivity is not None:
        for key, depths in (("with_lanes", with_lanes), ("free_shuffles", free_shuffles)):
            sensitivity[key] = max(sensitivity[key], max(depths.values(), default=0))

    # Break ties by the printed order of outputs and operands.
    end = max(depth, key=depth.get, default=None)
    longest = depth.get(end, 0)
    while end is not None:
        if end in cost:
            critical_ops[cost[end]] += 1
        end = parent[end]

    # Count locally defined SSA values live immediately after each instruction.
    # An operand dying at an instruction may share a slot with its result.
    change = [0] * len(body)
    for src, last in last_use.items():
        change[defined[src]] += 1
        change[last] -= 1
    return dict(depth=longest, arithmetic=sum(ops.values()), ops=dict(ops),
                critical_ops=dict(critical_ops), peak_live=max(accumulate(change), default=0),
                forward_refs=forward_refs, adjacent=adjacent)


def analyze(text, entry, *, sensitivity=False):
    """Count the entry and each directly reachable function definition once.

    depth and peak_live are maxima across functions. critical_ops describes
    one longest chain. adjacent counts arithmetic instructions that depend
    on the preceding arithmetic instruction through zero or more free steps.
    forward_refs counts omitted SSA uses. peak_live counts temporary SSA
    values, excluding function arguments, in textual order across blocks.
    With sensitivity enabled, also report alternative unit-cost depths
    and counts of lane operations and scalar LLVM funnel shifts.
    """
    bodies = air._definitions(text)
    if not bodies.get(entry):
        raise ValueError(f"missing or empty AIR definition {entry}")
    pending, functions = [entry], {}
    ops = Counter()
    extra = (dict(with_lanes=0, free_shuffles=0, extracts=0, inserts=0,
                  funnel32=0, funnel64=0) if sensitivity else None)
    while pending:
        name = pending.pop()
        if name in bodies and name not in functions:
            functions[name] = _function(bodies[name], pending, extra)
            ops.update(functions[name]["ops"])
    critical = max(functions, key=lambda name: functions[name]["depth"])
    rows = functions.values()
    result = dict(depth=functions[critical]["depth"], arithmetic=sum(ops.values()),
                  functions=len(functions), ops=dict(ops), critical_function=critical,
                  critical_ops=functions[critical]["critical_ops"],
                  peak_live=max(row["peak_live"] for row in rows),
                  forward_refs=sum(row["forward_refs"] for row in rows),
                  adjacent=sum(row["adjacent"] for row in rows), per_function=functions)
    if sensitivity:
        result["sensitivity"] = extra
    return result


def _disassemble(path):
    return subprocess.check_output(
        ["xcrun", "-sdk", "macosx", "metal-opt", "-S", "-o", "-", Path(path).resolve()],
        text=True)


def inspect(path, entry):
    """Read a local AIR object without dispatching any GPU work."""
    return analyze(_disassemble(path), entry)


def inspect_sensitivity(path, entry):
    """Disassemble once. Compare the baseline to charging one unit per
    lane extract or insert, and separately to charging zero for shuffles.
    Funnel counts include scalar llvm.fshl and llvm.fshr by operand width.
    """
    return analyze(_disassemble(path), entry, sensitivity=True)
