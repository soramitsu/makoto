"""Check short-circuit tests in the same stream as the caller's candidate loads."""
import argparse
from collections import Counter
from pathlib import Path
import re
import shutil
from tempfile import TemporaryDirectory

import arena_capture
import local_limit_capture as limits
import local_lookup_capture as lookup
import local_wire
import plain_capture
from retry_c import require
import table_cases_c

HERE = Path(__file__).resolve().parent
INCLUDE = '#include "local_predicate_observe.c"\n'
ATOMS = ("k.len == key.f0.len", "!k.len", "!lookup_compare(k.ptr, key.f0.ptr, k.len)")
PROBES = tuple(f"lookup_predicate(at, {i}, k.len, key.f0.len, {expr})"
               for i, expr in enumerate(ATOMS, 1))


def condition(lengths, empty, compare):
    return f"if ({lengths} && ({empty} || {compare})) break;"


def prepare(directory, fixture):
    """Keep the C operators in place, including the short circuit around memcmp."""
    start = "int main(void) {"
    old, new = condition(*ATOMS), condition(*PROBES)
    require("lookup_predicate" not in fixture and INCLUDE not in fixture and
            fixture.count(start) == fixture.count(old) == 1, "unexpected lookup predicate")
    text = fixture.replace(start, INCLUDE+start).replace(old, new)
    erased = text.replace(INCLUDE, "")
    for probe, atom in zip(PROBES, ATOMS, strict=True):
        require(erased.count(probe) == 1, "ambiguous predicate probe")
        erased = erased.replace(probe, atom)
    require(erased == fixture, "predicate probes changed lookup")
    shutil.copyfile(HERE / "local_predicate_observe.c", directory / "local_predicate_observe.c")
    return text


def parse(lines):
    # Record positions BEFORE separating the two streams. In particular
    # the recorded result of !memcmp must immediately follow its C marker.
    others, markers = [], []
    for line in lines:
        if not line.startswith("P"):
            others.append(line)
            continue
        fields = line.split(" ")
        require(fields[0] == "P" and len(fields) == 8 and
                all(re.fullmatch(r"0|[1-9][0-9]{0,19}", x) and int(x) < 2**64 for x in fields[1:]),
                "malformed predicate")
        n, tick, index, site, size, width, truth = map(int, fields[1:])
        require(1 <= n <= 35 and index < 8 and 1 <= site <= 3 and size <= 8 and width <= 8
                and truth <= 1, "out-of-range predicate")
        markers.append((len(others), n, tick, index, site, size, width, truth))
    return others, markers


def attach_lookup(rows, record):
    """Decode ordinary records and predicate positions from the same checked log."""
    others, markers = parse(local_wire.lines(record["wire"][1]))
    lookup.attach(others, rows, record)
    return markers


def expected(record):
    position = 0
    for n, (lookup_row, frame) in enumerate(zip(record["lookup"], record["headers"], strict=True), 1):
        steps, candidates = lookup_row[:2]
        width, tick = len(steps), frame[1]
        position += 2+width  # query, each hash byte, selected bucket
        for index, stored, code in candidates:
            size = len(stored)
            position += 1  # candidate
            yield (position, n, tick, index, 1, size, width, int(size == width))
            if size == width:
                yield (position, n, tick, index, 2, size, width, int(not size))
                if size:
                    position += 1  # memcmp
                    yield (position, n, tick, index, 3, size, width, int(code == 2))
        position += 1  # exit


def check(record, markers):
    require(markers == list(expected(record)), "wrong predicate evaluation")


def grouped(markers):
    rows = [[] for _ in range(35)]
    for _, n, _, index, site, size, width, truth in markers:
        rows[n-1].append((index, site, size, width, truth))
    return rows


def controls(record, markers):
    count = 0

    def reject(f, message):
        nonlocal count
        try:
            f()
        except ValueError as exc:
            require(str(exc) == message, "unexpected predicate rejection")
        else:
            raise ValueError(f"accepted changed predicate ({message})")
        count += 1

    def changed(i, replacement, remove=1):
        altered = markers[:i]+replacement+markers[i+remove:]
        reject(lambda: check(record, altered), "wrong predicate evaluation")

    for i, e in enumerate(markers):
        changed(i, [(*e[:-1], 1-e[-1])])
    # Test 2 on call 16 must occur between candidate and comparison.
    i = next(i for i, m in enumerate(markers) if m[1] == 16 and m[4] == 2)
    a, b, c = markers[i-1:i+2]
    require(a[4] == 1 and c[4] == 3 and a[0] == b[0] == c[0]-1, "review predicate controls")
    for field in (1, 2, 3, 5, 6):
        changed(i, [(*b[:field], b[field]+1, *b[field+1:])])
    changed(i, [])
    changed(i, [b, b])
    changed(i-1, [b, a], 2)
    # These two edits preserve both projected streams exactly.
    changed(i, [(c[0], *b[1:])])
    changed(i+1, [(b[0], *c[1:])])
    errors = {
        "malformed predicate": [(0, "PP"), (1, "01"), (2, str(2**64)), (3, "-1"), (7, "1 0")],
        "out-of-range predicate": [(1, "36"), (3, "8"), (4, "0"), (5, "9"), (7, "2")],
    }
    for message, changes in errors.items():
        for k, value in changes:
            row = "P 16 1 0 2 1 1 0".split()
            row[k] = value
            reject(lambda: parse([" ".join(row)]), message)
    return count


def attach(record, markers):
    check(record, markers)
    require(Counter((m[4], m[7]) for m in markers) ==
            {(1, 0): 16, (1, 1): 40, (2, 0): 38, (2, 1): 2, (3, 0): 24, (3, 1): 14},
            "incomplete predicate schedule")
    record["predicate"] = grouped(markers)
    record["predicate_rejections"] = controls(record, markers)
    record["predicate_positions"] = markers
    return record["predicate"]


def variant(work, sanitize):
    """Repeat !k.len only when it has just returned false."""
    import local_guard_capture as guard

    rows, owners = arena_capture.inputs(work)
    commands = table_cases_c.inputs(rows).splitlines()[1:]
    with TemporaryDirectory(prefix="table-predicate-") as tmp:
        directory = Path(tmp)
        code, fixture = guard.prepare(directory, work)
        fixture = prepare(directory, lookup.prepare(directory, guard.instrument(fixture, True)))
        shutil.copyfile(HERE / "local_guard_observe.c", directory / "local_guard_observe.c")
        (directory / "process.c").write_text(limits.prepare(directory, guard.instrument(code)))
        arena = directory / "arena_observe.c"
        arena.write_text(plain_capture.fresh_slots(arena.read_text()))
        lengths, empty, compare = PROBES
        new = condition(lengths, empty, f"({empty} || {compare})")
        (directory / "table_cases.c").write_text(fixture.replace(condition(*PROBES), new))
        arena_capture.build(directory, sanitize, True, True)
        record, _, _, _, marks, guards = guard.observe(directory, rows, owners, commands, "Fresh", limits=True)
        record["guards"] = guard.decode(rows, owners, record, marks, guards)
        markers = attach_lookup(rows, record)
        limits.check(record, record["limits"])

    # Keep the extra observations for Lean. Require the corrected record
    # to pass the same reader, then reject each actual duplicate alone.
    corrected, repeats = [], []
    for event in markers:
        if corrected and event == corrected[-1]:
            require(event[4] == 2 and event[-1] == 0, "unexpected repeated test")
            repeats.append((len(corrected), event))
        else:
            corrected.append(event)
    check(record, corrected)
    require(len({i for i, _ in repeats}) == len(repeats) == 38, "incomplete repeated tests")
    for i, event in repeats:
        try:
            check(record, corrected[:i]+[event]+corrected[i:])
        except ValueError as exc:
            require(str(exc) == "wrong predicate evaluation", "unexpected repeat rejection")
        else:
            raise ValueError("accepted a repeated empty-key test")
    build = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"All previous lookup, reply and descriptor checks passed in fresh slots with {build}. "
          "Rejected 38 repeated empty-key tests.", flush=True)
    return grouped(markers)


if __name__ == "__main__":
    import local_guard_capture as guard

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", type=Path, required=True)
    args = parser.parse_args()
    for sanitize in (False, True):
        records = guard.capture(args.history, sanitize)
        for mode in ("System", "Reuse", "Fresh"):
            record = records[mode]
            require(record["predicate"] == records["System"]["predicate"], "different predicate traces")
            require(record["predicate_rejections"] == 154, "incomplete predicate controls")
        build = "ASan and UBSan" if sanitize else "ordinary C"
        print(f"Checked 56 length tests, 40 empty-key tests and 38 comparison results per layout with {build}. "
              "Rejected 154 altered observations per layout.", flush=True)
        variant(args.history, sanitize)
