#!/usr/bin/env python3
"""Read the bounded relink and check its direct control transfers as data.

The observer has different text addresses. Normalize only its adapter
call displacement, and only after verifying the destination in each
image. The caller coverage map describes encodings, not reachability.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct

if __package__:
    from . import bridge_probe as probe
else:
    import bridge_probe as probe

image, require = probe.boundary_image, probe.require
CALLER_SHA256 = "036ed627376d0d4352f39304117927beca4c7212ad4aedd443e2a23cbcc83809"
RANGES = (
    (0, 16, "BridgeInit"), (13, 14, "PushCopy"),
    (16, 25, "BoundaryImage"), (21, 23, "PushCopy"), (25, 50, "PushCopy"),
    (50, 53, "BoundaryImage"), (53, 82, "RefillImage"), (82, 101, "BoundaryImage"),
    (101, 185, "RefillImage"), (185, 228, "BoundaryImage"),
    (228, 240, "BridgeTuple"), (240, 248, "BridgeExit"), (248, 290, "BridgeEdges"),
)
DESTINATIONS = {
    20: 0x100007258, 187: 0x10000701c, 197: image.ADAPTER, 219: 0x10000180c,
    252: 0x10003a214, 258: 0x100039c30, 264: 0x10003a304, 268: 0x10003a478,
    279: 0x10003a384, 282: 0x10000180c, 284: 0x10003e3f0, 287: 0x10000180c,
    289: 0x10003e3f0,
}


def coverage(ranges):
    counts = [0]*290
    for start, end, _ in ranges:
        require(0 <= start < end <= len(counts), "caller range")
        for i in range(start, end):
            counts[i] += 1
    require(all(counts), "missing caller word")
    require(max(counts) == 2 and [i for i, n in enumerate(counts) if n == 2] == [13, 21, 22],
            "unexpected caller overlap")
    return {"unique": len(counts), "overlap": [13, 21, 22], "fragments": [list(r) for r in ranges]}


def signed(value, width):
    return (value & ((1 << width)-1)) - ((value >> (width-1)) & 1)*(1 << width)


def inspect(base, words):
    require(base == image.BASE and len(words) == 290, "wrong bounded caller")
    calls, jumps, returns, traps = [], [], [], []
    for i, w in enumerate(words):
        if w >> 26 == 0x25:
            addr = base + 4*(i + signed(w, 26))
            calls.append([i, addr, base + 4*(i+1)])
        elif w >> 26 == 5:
            jumps.append([i, i + signed(w, 26)])
        elif w >> 24 == 0x54 or (w >> 25) & 0x3f == 0x1a:
            jumps.append([i, i + signed(w >> 5, 19)])
        elif (w >> 25) & 0x3f == 0x1b:
            jumps.append([i, i + signed(w >> 5, 14)])
        elif w == 0xd65f03c0:
            returns.append(i)
        elif w & 0xffe0001f == 0xd4200000:
            traps.append(i)
    require({i: dst for i, dst, _ in calls} == DESTINATIONS, "wrong caller destination")
    require(all(0 <= dst < len(words) for _, dst in jumps), "branch outside caller")
    require(returns == [247] and traps == [269], "wrong return or trap")
    require([edge for edge in jumps if edge[0] < 248 <= edge[1]] ==
            [[24, 270], [167, 266], [203, 248], [214, 259], [225, 254], [227, 254]],
            "unexpected exceptional edge")
    digest = sha256(struct.pack("<290I", *words)).hexdigest()
    require(digest == CALLER_SHA256, "changed caller bytes")
    return {"entry": base, "sha256": digest, "direct_calls": calls, "branches": jumps,
            "return": returns[0], "trap": traps[0], "coverage": coverage(RANGES)}


def check(path):
    machine = probe._read(path, False)
    bodies = probe._body(machine)
    require([machine[k][0] for k in ("adapter", "kernel")] == [image.ADAPTER, image.BATCH],
            "wrong relink addresses")
    caller = image.code._code(image.arm.Image(path), image.SUFFIX)
    record = inspect(*caller)
    record["normalized"] = {k: sha256(v).hexdigest() for k, v in bodies.items()}
    return record


def controls(path):
    check(path)
    base, words = image.code._code(image.arm.Image(path), image.SUFFIX)
    labels = []

    def reject(label, op, reason):
        try:
            op()
        except ValueError as err:
            require(str(err) == reason, "unexpected rejection for " + label)
            labels.append(label)
        else:
            raise ValueError("accepted " + label)

    for i in DESTINATIONS:
        for bit in (0, 25, 31):
            w = words.copy()
            w[i] ^= 1 << bit
            reject(f"call {i} bit {bit}", lambda: inspect(base, w), "wrong caller destination")
    for i in (24, 167, 203, 214, 225, 227):
        w = words.copy()
        w[i] ^= 1 << 5
        reject(f"branch {i}", lambda: inspect(base, w), "unexpected exceptional edge")
    for i in (247, 269):
        w = words.copy()
        w[i] ^= 1
        reject(f"terminal {i}", lambda: inspect(base, w), "wrong return or trap")
    for i, part in enumerate(RANGES):
        why = "unexpected caller overlap" if i in (1, 3) else "missing caller word"
        reject(f"omit range {part[0]}..{part[1]}",
               lambda: coverage(RANGES[:i]+RANGES[i+1:]), why)
    reject("duplicate range", lambda: coverage(RANGES+(RANGES[-1],)), "unexpected caller overlap")
    return labels


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--image", type=Path, required=True)
    p.add_argument("--controls", action="store_true")
    args = p.parse_args()
    data = check(args.image)
    if args.controls:
        data["controls"] = controls(args.image)
    print(json.dumps(data, indent=2, sort_keys=True))
