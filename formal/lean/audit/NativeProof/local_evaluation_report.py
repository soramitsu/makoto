"""Reconstruct the order of both C logs from the table and allocation plans."""
import argparse
from itertools import pairwise
import json
from pathlib import Path

import arena_capture
import header_capture
import local_guard_capture
import local_lookup_report
import local_report
import local_timeline
import transfer_capture
from local_report import line
from retry_c import require

NAMES = {
    "Q": "query", "H": "hash byte", "K": "stored key", "C": "memcmp",
    "B": "entry image", "S": "search complete", "E": "return image", "L": "descriptor",
    "G": "guard", "F": "release",
    "T": ["growth copy", "append", "replace", "save entry", "shift", "save value"],
    "W": ["capacity", "pointer", "increment", "decrement"],
    "P": {1: "equal lengths", 2: "empty key", 3: "equal bytes"},
    "D": {28: "append fault", 31: "direct index", 32: "erase fault", 41: "free vector"},
}


def outer(row, call, previous, events, lookup):
    """Insert writes and transfers at the allocation ticks which expose them."""
    _, _, slot, size, cap, stop, found, _, _ = lookup
    hit = stop if found else None
    moves = list(transfer_capture.operations(row, call, hit, slot, previous))
    # Only the site, tick and ordinal are needed from the write plan.
    words = list(header_capture.expected(row, call, events, (0, size, cap), slot, 0, hit))
    start = int(bool(call["key"])) + int(bool(call["value"]))
    finish = len(events)-len(call["caller"])
    marks = [("B", start, 0), ("S", start, 0)]
    done = 0
    for tick in range(start, len(events)+1):
        while True:
            if words and words[0][1:3] == [tick, done]:
                marks.append(("W", tick, words.pop(0)[0]))
            elif moves and moves[0][1] == tick:
                marks.append(("T", tick, moves.pop(0)[0]))
                done += 1
            else:
                break
        if tick == finish:
            marks.append(("E", tick, 0))
        if tick < len(events) and events[tick][0] == "F":
            marks.append(("F", tick, int(events[tick][1] not in call["retired"])))
    require(not words and not moves, "unplaced write or transfer")
    return marks


def merge(marks, samples, order, tests, released):
    """Use the existing sample ordinals and guard phases, retaining tied events."""
    end = next(i for i, m in enumerate(marks) if m[0] == "E")
    start, finish = marks[0][1], marks[end][1]
    position = current = 0
    tick = start
    samples, tests = iter(samples), iter(tests)
    for site, bit in order:
        if site == 0:
            s = next(samples)
            require(bit == int(s["site"]), "wrong local site")
            position, tick = int(s["markers_before"]), int(s["tick"])
            event = ("L", tick, bit)
        elif site <= 11:
            if site <= 3:
                position, tick = (1 if site == 1 else 2), start
            elif site > 4:
                extra = released if site == 11 else 0
                position, tick = end+int(site >= 10)+extra, finish+extra
            # Guard 4 is evaluated immediately after the append argument.
            event = ("G", tick, site, bit)
        else:
            # Every generated condition immediately follows its trigger.
            test, a, b, taken = next(tests)
            require((site, bit) == (test, taken), "wrong test")
            if site == 41:
                require(a == tick, "wrong destructor tick")
                a, b = b, 0
            event = ("D", tick, site, a, b, bit)
        require(current <= position <= len(marks), "bad marker position")
        yield from marks[current:position]
        current = position
        yield event
    require(next(samples, None) is None and next(tests, None) is None, "unused local observation")
    yield from marks[current:]


def caller(lookup):
    steps, candidates = lookup[:2]
    width = len(steps)
    yield "Q", ()
    for i in range(width):
        yield "H", (i,)
    yield "B", ()
    for i, key, code in candidates:
        n = len(key)
        yield "K", (i,)
        yield "P", (i, 1, n, width, int(n == width))
        if n != width:
            continue
        yield "P", (i, 2, n, width, int(n == 0))
        if n:
            yield "C", (i,)
            yield "P", (i, 3, n, width, int(code == 2))
    yield "E", ()


def render(work):
    rows, owners = arena_capture.inputs(work)
    arena = json.loads((work/"arena.json").read_bytes())
    _, expected = local_lookup_report.render(work)
    samples = local_lookup_report.by_call(local_report.render(work)["local-steps.tsv"])
    data = [line("marker", "call", "step", "phase", "tick", "tag", "action", "site", "candidate",
                 "left", "right", "taken")]
    swaps = [line("call", "first_marker", "second_marker", "first", "second", "same_tick")]
    timeline, marks, phases, positions, predicates = [], [], [], [], []
    previous = {"buckets": [[] for _ in range(4)], "storage": [0]*4}
    offset = 0
    calls = zip(rows, owners["calls"], arena["calls"], expected["lookup"], samples,
                expected["limit_order"], expected["limits"], strict=True)
    for n, (row, call, events, lookup, local, order, tests) in enumerate(calls, 1):
        external = outer(row, call, previous, events, lookup)
        released = int(row["op"] == "remove" and bool(call["key"]))
        sequence = list(merge(external, local, order, tests, released))
        timeline.append(sequence)
        previous = call
        phase, predicate = [], []
        start = external[0][1]
        for step, (tag, args) in enumerate(caller(lookup), 1):
            phase.append((0, start, ord(tag)))
            if tag == "P":
                positions.append((offset, n, start, *args))
                predicate.append(args)
                index, site, a, b, bit = args
                label = NAMES[tag][site]
            else:
                offset += 1
                index = args[0] if tag in ("K", "C") else "-"
                site = a = b = bit = "-"
                label = {"B": "bucket", "E": "exit"}.get(tag, NAMES[tag])
            data.append(line(len(data), n, step, "lookup", start, tag, label, site, index, a, b, bit))
        phases.append(phase)
        predicates.append(predicate)
        for j, (a, b) in enumerate(pairwise(sequence), len(data)):
            if ((a[0] in "GD" and b[0] in local_timeline.OUTER) or
                    (b[0] in "GD" and a[0] in local_timeline.OUTER)):
                swaps.append(line(n, j, j+1, a[0]+str(a[2]), b[0]+str(b[2]), int(a[1] == b[1])))
        for i, (tag, tick, site, *fields) in enumerate(sequence, len(phase)+1):
            label = NAMES[tag] if tag not in "TWD" else NAMES[tag][site]
            a, b, bit = fields if tag == "D" else ("-", "-", fields[0] if tag == "G" else "-")
            data.append(line(len(data), n, i, "call", tick, tag, label, site, "-", a, b, bit))
            if tag in local_timeline.OUTER:
                marks.append([ord(tag), n, tick, site])
    cleanup = []
    for i, event in enumerate(arena["cleanup"][-1]):
        require(event[0] == "F", "non-release during cleanup")
        cleanup.append(("F", i, 1))
        marks.append([ord("F"), 36, i, 1])
        data.append(line(len(data), 36, i+1, "cleanup", i, "F", "release bucket", 1, "-", "-", "-", "-"))
    timeline.append(cleanup)
    require(len(data) == 1524 and len(swaps) == 183 and offset == 245, "wrong timeline size")
    local_timeline.controls(timeline)
    expected.update(timeline=timeline, predicate=predicates, predicate_positions=positions,
                    phases=phases, markers=marks)
    return {"timeline.tsv": "".join(data), "adjacent-swaps.tsv": "".join(swaps)}, expected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", required=True, type=Path)
    parser.add_argument("--observe", action="store_true")
    dest = parser.add_mutually_exclusive_group()
    dest.add_argument("--write", type=Path, help="create a directory for both indexes")
    dest.add_argument("--check", type=Path, help="check both indexes in this directory")
    args = parser.parse_args()
    tables, expected = render(args.history)
    if args.write:
        args.write.mkdir()
    for name, text in tables.items():
        if args.write:
            (args.write/name).write_bytes(text.encode("ascii"))
        if args.check:
            require((args.check/name).read_bytes() == text.encode("ascii"), f"changed {name}")
    print("Reconstructed 1,523 markers and 182 adjacent swaps from the plans.")
    if args.observe:
        for sanitize in (False, True):
            captured = local_guard_capture.capture(args.history, sanitize)
            for layout in ("System", "Reuse", "Fresh"):
                for field, value in expected.items():
                    require(captured[layout][field] == value, f"different {field} in {layout}")
            print("Matched all lookup and shared markers in all three layouts.", flush=True)
