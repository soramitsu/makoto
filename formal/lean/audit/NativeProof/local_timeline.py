"""Preserve the full order of the direct-table log without retaining process addresses."""
from collections import Counter
from itertools import pairwise
import re

from retry_c import require

OUTER = "BSWTFE"
SIZES = {"B": 35, "S": 35, "W": 42, "T": 45, "F": 50, "E": 35, "L": 548, "G": 262, "D": 92}


def collect(lines):
    """Project only after the existing readers validate the original fields."""
    rows = []
    counts = Counter()
    for line in lines:
        tag, n, tick, *fields = line.split(" ")
        require(tag in SIZES, "unknown timeline marker")
        n, tick = int(n), int(tick)
        if n == len(rows)+1:
            rows.append([])
        require(1 <= n == len(rows) <= 36, "noncontiguous timeline")
        if tag in OUTER:
            site = int(fields[0]) if tag in "WTF" else 0
            event = (tag, tick, site)
        elif tag == "L":
            event = (tag, tick, int(fields[0]))
        else:
            require(len(fields) == (4 if tag == "D" else 2), "wrong decision width")
            event = (tag, tick, *map(int, fields))
        rows[-1].append(event)
        counts[tag] += 1
    require(counts == SIZES and len(rows) == 36, "incomplete timeline")
    return rows


def projections(row):
    outer, local, samples = [], [], []
    for event in row:
        if event[0] in OUTER:
            outer.append(event)
        else:
            local.append(event)
            if event[0] == "L":
                samples.append((len(outer), event))
    return outer, local, samples


def controls(rows):
    """Exchange each adjacent decision and nonlocal marker independently."""
    changed = tied = 0
    for row in rows:
        original = projections(row)
        for j, (a, b) in enumerate(pairwise(row)):
            if not ((a[0] in "GD" and b[0] in OUTER) or (b[0] in "GD" and a[0] in OUTER)):
                continue
            swapped = row.copy()
            swapped[j], swapped[j+1] = b, a
            require(projections(swapped) == original and swapped != row, "bad timeline control")
            changed += 1
            tied += a[1] == b[1]
    require((changed, tied) == (182, 162), "unexpected timeline control coverage")
    return changed, tied


def marker(event):
    tag, tick, site, *args = event
    if tag in OUTER:
        return f"({tick}, .outer {ord(tag)} {site})"
    name = {"L": "sample", "G": "branch", "D": "test"}[tag]
    fields = " ".join(map(str, (site, *args)))
    return f"({tick}, .{name} {fields})"


def partition(lines):
    """Count preceding non-lookup markers in each call, before separating U."""
    other, phases = [], [[] for _ in range(35)]
    row = count = 0
    for line in lines:
        tag, call, tick, *_ = line.split(" ")
        n = int(call)
        if n != row:
            require(n == row+1 and n <= 36, "wrong phase row")
            row, count = n, 0
        if tag == "U":
            require(1 <= n <= 35 and re.fullmatch(r"U [1-9][0-9]? (0|[1-9][0-9]{0,19}) [QHBKCPE]", line)
                    and int(tick) < 2**64, "bad lookup phase")
            phases[n-1].append((count, int(tick), ord(line[-1])))
        else:
            other.append(line)
            count += 1
    return other, phases


def before_entry(phases):
    require(all(row and row[0][2] == ord("Q") and row[-1][2] == ord("E")
                and all(offset == 0 for offset, _, _ in row) for row in phases), "late lookup")


def malformed():
    bad = ["U 01 1 Q", "U 1 00 Q", "U 1 -1 Q", f"U 1 {2**64} Q", "U 1 0 QQ",
           "U 1 0 X", "U 1 0", "U 1 0 Q ", "U 1 0 Q 1", "U 0 0 Q"]
    for line in bad:
        try:
            partition([line])
        except ValueError as exc:
            require(str(exc) == "bad lookup phase", "unexpected phase rejection")
        else:
            raise ValueError("accepted malformed lookup phase")
    return len(bad)


def match_lookup(lines, phases):
    before_entry(phases)
    expected = [[chr(tag), str(i), str(tick)] for i, row in enumerate(phases, 1) for _, tick, tag in row]
    require([line.split(" ")[:3] for line in lines] == expected, "inconsistent lookup phase")


def crossings(lines):
    """Move each lookup exit after the entry image, retaining both projections."""
    original, phases = partition(lines)
    before_entry(phases)
    count = 0
    for i, (exit_line, image) in enumerate(pairwise(lines)):
        if not (exit_line.startswith("U ") and exit_line.endswith(" E")):
            continue
        require(image.split(" ")[:3] == ["B", *exit_line.split(" ")[1:3]], "review lookup exit")
        altered = lines.copy()
        altered[i], altered[i+1] = image, exit_line
        other, changed = partition(altered)
        require(other == original and
                [[e[1:] for e in row] for row in phases] == [[e[1:] for e in row] for row in changed],
                "changed phase projections")
        try:
            before_entry(changed)
        except ValueError as exc:
            require(str(exc) == "late lookup", "unexpected lookup phase rejection")
        else:
            raise ValueError("accepted delayed lookup exit")
        count += 1
    require(count == 35 and sum(map(len, phases)) == 379, "incomplete lookup phases")
    return count
