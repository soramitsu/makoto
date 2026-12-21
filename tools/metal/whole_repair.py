"""Generate a local extract rewrite from a decoded Metal spill and reload.

This is a profile hint. The device compiler can reorder, fold or split
instructions. Recompile, inspect, check outputs and retime every candidate.
"""
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import re

if __package__:
    from . import whole_pgo
else:
    import whole_pgo

pressure = whole_pgo.extract_mix.extract_pressure


def locate(listing, row):
    """Find the first paired extract distance inside a single word spill."""
    data = row["analysis"]
    sites = data["sites"]
    if (len(sites) != 2 or [list(site[1:]) for site in sites] !=
            [["threadgroup_store", 0, 4], ["threadgroup_load", 0, 4]] or
            data["traffic_bytes"] != {"threadgroup_store": 4, "threadgroup_load": 4} or
            row["pipeline"]["threadgroup_bytes"] != 0):
        raise ValueError("expected one isolated word spill")
    begin, end = (site[0] for site in sites)
    if any(type(n) is not int for n in (begin, end)) or not 0 <= begin < end:
        raise ValueError("invalid spill lifetime")
    code = bytearray()
    ops, counts = Counter(), Counter()
    memory, inside = [], []
    for line in listing.splitlines():
        address, encoded, op, *args = line.split(maxsplit=3)
        pc = len(code)
        if not re.fullmatch("[a-fA-F0-9]+:", address) or int(address[:-1], 16) != pc:
            raise ValueError("different listing offsets")
        code.extend(bytes.fromhex(encoded))
        ops[op] += 1
        if op.startswith(("threadgroup_", "stack_")):
            memory.append((pc, op))
        if op == "extr":
            shift = int(args[0].rsplit(",", 1)[-1])
            if begin < pc < end:
                inside.append((shift, counts[shift]))
            counts[shift] += 1
    if (sha256(code).hexdigest() != row["main"] or
            len(code) != row["text_bytes"] - row["main_offset"] or
            memory != [(begin,"threadgroup_store"), (end,"threadgroup_load")] or
            dict(ops) != data["ops"] or sum(ops.values()) != data["instructions"]):
        raise ValueError("different native body or memory sites")
    if len(inside) < 2:
        raise ValueError("no extract pair inside the spill")
    distance, before = inside[0]
    if before % 2 or inside[1] != (distance, before + 1) or not 1 <= distance < 32:
        raise ValueError("ambiguous extract pair")
    return distance, before // 2


def emit(source, entry, device, width, grid, plan):
    """Compile only the source transformations, including a measured ceiling."""
    prepared = whole_pgo._prepare(source, plan.get("extracts", []))
    edits = [((i, name), policy) for i, name, policy in plan["changes"]]
    text = whole_pgo.carry_pgo.carry_placement.lower(prepared, edits)
    choices = whole_pgo.residency.launch.variants(text, entry, device, width, grid, fine=True)
    if plan["ceiling"] not in choices:
        raise ValueError("unsupported launch ceiling")
    return choices[plan["ceiling"]]


def variants(source, entry, device, width, grid, plan, row, listing):
    """Try both halves independently and together near one observed spill.

    Use the native pair rank only as an ordinal hint in the original SSA
    element. Select one source pair per element. Never modify the parent.
    """
    if row["entry"] != entry or row["pipeline"]["registry_id"] != device["registry_id"]:
        raise ValueError("different entry or device")
    original = emit(source, entry, device, width, grid, plan)
    if sha256(original.encode()).hexdigest() != row["source"]:
        raise ValueError("changed source for spilling parent")
    shift, index = locate(listing, row)
    sizes = {sum(int(m[4]) == shift for m in pressure._EXTRACT.finditer(block[0]))
             for block in pressure._ELEMENT.finditer(source)}
    if len(sizes) != 1:
        raise ValueError("inconsistent source elements")
    members = sizes.pop()
    if members % 2 or not 0 <= index < members // 2 <= 256:
        raise ValueError("no corresponding source pair")
    period = 1 << (members // 2 - 1).bit_length()
    for mode in ("low", "high", "split"):
        new = deepcopy(plan)
        new.setdefault("extracts", []).append([shift, mode, period, index])
        yield mode, new, emit(source, entry, device, width, grid, new)
