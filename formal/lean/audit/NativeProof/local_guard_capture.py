"""Observe the direct caller and generated branches in the shared table log."""
import argparse
from pathlib import Path
import re
import shutil
import tempfile

import arena_capture
import header_capture
import local_capture
import local_limit_capture
import local_lookup_capture
import local_output
import local_submission_capture
import local_predicate_capture
import local_stream
import local_timeline
import local_wire
import plain_capture
from retry_c import require
import table_cases_c
import transfer_capture

HERE = Path(__file__).resolve().parent
INCLUDE = '#include "local_guard_observe.c"\n'
# Keep the dispatch distinct from input initialization and ledger updates.
SITES = {
    ("main", "insert", "{"): 1,
    ("mk_fn22", "(v6).tag", "{"): 2,
    ("mk_fn24", "(v5).tag", "{"): 3,
    ("mk_fn28", "v4", "{"): 4,
    ("mk_fn29", "(v5).tag == UINT32_C(1)", "{"): 5,
    ("mk_fn22", "v18", "{"): 6,
    ("main", "!error && r.u.v0.f0.tag",
     "local_sample(23, &(r.u.v0.f0.value), sizeof(r.u.v0.f0.value));"+local_capture.MARK): 7,
    ("main", "!error", "old = r.u.v0.f0;"): 8,
    ("main", "old.tag", "local_sample(24, &(old.value), sizeof(old.value));"+local_capture.MARK): 9,
    ("main", "!insert", "{"): 10,
    ("main", "hit", "{"): 11,
}


def instrument(source, harness=False, *, conditions=SITES):
    require("local_guard" not in source, "duplicate guard observer")
    sites = {(fn, f"if ({cond}) {body}"): (site, cond) for (fn, cond, body), site in conditions.items()
             if (fn == "main") == harness}
    fn, replacements, output = None, {}, []
    for line in source.splitlines(keepends=True):
        start = re.match(r"^(?:static \w+|int) (\w+)\(.*\) \{$", line)
        if start:
            fn = start[1]
        target = sites.get((fn, line.strip()))
        if target:
            site, cond = target
            hook = f"local_guard({site}, !!({cond}))"
            replacements[hook] = cond
            line = line.replace(f"if ({cond})", f"if ({hook})", 1)
        output.append(line)
        if line == '#include "local_observe.c"'+local_capture.MARK+"\n":
            output.append(INCLUDE)
        if line.startswith("}"):
            fn = None
    text = "".join(output)
    require(len(replacements) == len(sites) and text.count(INCLUDE) == int(not harness),
            "missing guard observer")
    erased = text.replace(INCLUDE, "")
    for hook, cond in replacements.items():
        require(erased.count(hook) == 1, "ambiguous guard observer")
        erased = erased.replace(hook, cond)
    require(erased == source, "guard observer changed the original condition")
    return text


def split(lines):
    """Count all preceding non-guard markers, including empty moves and caller drops."""
    others, marks, guards = [], [[] for _ in range(35)], [[] for _ in range(35)]
    row = 0
    for line in lines:
        tag, *args = line.split(" ")
        if tag == "G":
            m = re.fullmatch(r"G ([1-9][0-9]?) (0|[1-9][0-9]{0,19}) ([1-9]|10|11) ([01])", line)
            require(m and 1 <= row <= 35 and row == int(m[1]), "malformed guard observation")
            guards[row-1].append((len(marks[row-1]), *map(int, m.groups()[1:])))
            continue
        # The existing local and header readers validate the complete non-guard log.
        require(len(args) >= 2 and re.fullmatch(r"[1-9][0-9]?", args[0]) and int(args[0]) <= 36,
                "wrong marker row")
        row = int(args[0])
        others.append(line)
        if row <= 35:
            marks[row-1].append((tag, args[2] if tag == "L" and len(args) >= 3 else ""))
    return others, marks, guards


def interleave(lines):
    # Called after the raw parsers validate both record formats. Site
    # zero carries a descriptor sample. Positive sites carry decisions.
    groups = [[] for _ in range(35)]
    for line in lines:
        tag, n, _, *fields = line.split(" ")
        if tag in ("L", "G"):
            pair = (0, int(fields[0])) if tag == "L" else (int(fields[0]), int(fields[1]))
            groups[int(n)-1].append(pair)
    require(sum(map(len, groups)) == 810, "wrong combined observation count")
    return groups


def expected(row, call, result, frame, marks):
    insert = row["op"] == "insert"
    hit = result is not None
    present = call["previous"] is not None  # includes a present, empty vector
    _, start, _, writes, finish, _ = frame
    yield marks.index(("L", "2"))+1, start, 1, int(insert)
    yield marks.index(("S", ""))+1, start, 2 if insert else 3, int(hit)

    # L24, when present, immediately precedes E. L23 captures the inner
    # result before the guarded assignment to old on a replacement.
    end = marks.index(("E", ""))
    before_old = end-int(present)
    if insert:
        before_result = before_old-int(present)
        if not hit:
            pointer, = [w for w in writes if w[0] == 1]
            failed = 1-pointer[5]
            yield marks.index(("L", "8"))+1, pointer[1], 4, failed
            yield before_result, finish, 5, failed
            yield before_result, finish, 6, failed
        yield before_result, finish, 7, int(present)
        yield before_old, finish, 8, int(not call["error"])
    yield before_old, finish, 9, int(present)
    yield end+1, finish, 10, int(not insert)
    # Two observations precede a possible free of the borrowed query.
    released = int(not insert and bool(call["key"]))
    yield end+1+2*int(not insert)+released, finish+released, 11, int(hit)


def decode(rows, owners, record, marks, guards):
    paths = []
    calls = zip(rows, owners["calls"], record["results"], record["headers"], marks, guards, strict=True)
    for n, (row, call, result, frame, events, observed) in enumerate(calls, 1):
        require(observed == list(expected(row, call, result, frame, events)), f"wrong guard path at call {n}")
        paths.append([(site, taken) for _, _, site, taken in observed])
    require(sum(map(len, paths)) == 262, "wrong guard coverage")
    return paths


def controls(rows, owners, record, lines):
    count = 0

    def reject(changed, message):
        nonlocal count
        try:
            _, marks, guards = split(changed)
            decode(rows, owners, record, marks, guards)
        except ValueError as exc:
            if str(exc) != message:
                raise
        else:
            raise ValueError("accepted altered guard log")
        count += 1

    def index(site, row=None):
        for i, line in enumerate(lines):
            fields = line.split()
            if fields[0] == "G" and int(fields[3]) == site and (row is None or int(fields[1]) == row):
                return i
        raise ValueError("missing guard control site")

    for site in SITES.values():
        i = index(site)
        changed = lines.copy()
        changed[i] = lines[i][:-1]+str(1-int(lines[i][-1]))
        reject(changed, "wrong guard path at call "+lines[i].split()[1])
    # The first refused append has no argument grants or frees. Sites 5
    # and 6 take the same branch at the same tick but cannot be exchanged.
    i = index(5, 2)
    require(lines[i:i+2] == ["G 2 0 5 1", "G 2 0 6 1"], "review refusal controls")
    for replacement in ([], [lines[i], lines[i]], ["G 2 1 5 1"]):
        reject(lines[:i]+replacement+lines[i+1:], "wrong guard path at call 2")
    reject(lines[:i]+[lines[i+1], lines[i]]+lines[i+2:], "wrong guard path at call 2")
    for bad in ("G 2 0 5 2", "G 2 0 05 1", "G 3 0 5 1", "G 2 0 5 1 0"):
        reject(lines[:i]+[bad]+lines[i+1:], "malformed guard observation")
    # Preserve the entire stream of guard decisions, moving only the
    # successful test for the inner field after the read it should guard.
    i = index(7, 16)
    require(lines[i+1].startswith("L 16 ") and lines[i+1].split()[3] == "23", "review result control")
    reject(lines[:i]+[lines[i+1], lines[i]]+lines[i+2:], "wrong guard path at call 16")
    return count


def observe(directory, rows, owners, commands, mode, *, limits=False, readback=False):
    """Replay all other observations before examining branch decisions."""
    log = directory / "transfer.log"
    log.unlink(missing_ok=True)
    if limits:
        (directory / "lookup.log").unlink(missing_ok=True)
    raw, reads = plain_capture.observe(directory, rows, owners, commands, mode, readback=readback)
    transfer = log.read_bytes()
    if limits:
        lookup = (directory / "lookup.log").read_bytes()
        local_wire.read(transfer, lookup)
    lines = local_wire.lines(transfer)
    if limits:
        lines, phases = local_timeline.partition(lines)
        local_timeline.match_lookup(local_wire.lines(lookup), phases)
        full = lines
        lines, tests = local_limit_capture.split(lines)
    others, marks, guards = split(lines)
    other, locals_ = local_capture.split(others)
    sites, frames = header_capture.parse(other)
    searched = plain_capture.decode(rows, owners, raw, reads)
    moved = transfer_capture.decode(rows, owners, searched, sites)
    record = header_capture.decode(rows, owners, moved, frames)
    record["locals"] = local_capture.decode(rows, owners, record, locals_)
    record["markers"] = header_capture.markers(other)
    if limits:
        # Preserve these files alongside the other three streams for the disposable replay.
        record["wire"] = transfer, lookup
        record["limits"] = tests
        record["limit_order"] = local_limit_capture.order(full)
        record["timeline"] = local_timeline.collect(full)
        record["phases"] = phases
    return record, sites, other, lines, marks, guards


def install(directory, guarded, fixture):
    """Build the same instrumented sources for the live run and order controls."""
    shutil.copyfile(HERE / "local_guard_observe.c", directory / "local_guard_observe.c")
    (directory / "process.c").write_text(local_limit_capture.prepare(directory, guarded))
    lookup = local_lookup_capture.prepare(directory, instrument(fixture, True))
    caller = local_predicate_capture.prepare(directory, lookup)
    (directory / "table_cases.c").write_text(local_output.prepare(directory, caller))


def run(directory, rows, owners, commands, code, fixture, sanitize, *, readback=False, before_build=None):
    """Add the guard observer after the local probes and run each layout once."""
    records = {}
    guarded = instrument(code)
    repeated = local_limit_capture.source_controls(directory, guarded)
    install(directory, guarded, fixture)
    if readback:
        local_submission_capture.install(directory)
    completed = []
    for mode in ("System", "Reuse", "Fresh"):
        if mode == "Fresh":
            arena = directory / "arena_observe.c"
            arena.write_text(plain_capture.fresh_slots(arena.read_text()))
        if before_build is not None:
            before_build(directory, mode)
        arena_capture.build(directory, sanitize, mode != "System", True)
        (directory / "output.lines").unlink(missing_ok=True)
        if readback:
            (directory / "submissions.bin").unlink(missing_ok=True)
        record, sites, other, lines, marks, guards = observe(
            directory, rows, owners, commands, mode, limits=True, readback=readback)
        completed.append(local_output.observe(directory, rows, record, mode == "Reuse"))
        if readback:
            local_submission_capture.attach(directory, record, mode, rows, owners)
        record["guards"] = decode(rows, owners, record, marks, guards)
        record["interleave"] = interleave(lines)
        rejected_bytes = local_wire.mutations(*record["wire"])
        require(rejected_bytes == 40, "missing byte controls")
        rejected_streams = local_stream.mutations(
            record["arena_bytes"], record["search_bytes"], record["reply_bytes"], rows)
        require(rejected_streams == 74, "missing allocation, search or reply byte controls")
        predicate = local_predicate_capture.attach_lookup(rows, record)
        local_predicate_capture.attach(record, predicate)
        local_limit_capture.check(record, record["limits"])
        records[mode] = record
        for key in ("markers", "guards", "interleave", "lookup", "limits", "limit_order",
                    "predicate", "predicate_positions", "timeline", "phases"):
            require(record[key] == records["System"][key], f"different {key} across layouts")
    records["Fresh"]["reordered"] = header_capture.ordering_controls(other)
    rejected = controls(rows, owners, records["Fresh"], lines)
    raw = local_wire.lines(records["Fresh"]["wire"][0])
    crossings = local_timeline.crossings(raw)
    raw, _ = local_timeline.partition(raw)
    bad = local_limit_capture.controls(records["Fresh"], raw)
    build = "ASan and UBSan" if sanitize else "ordinary C"
    changed, tied = local_timeline.controls(records["Fresh"]["timeline"])
    require(completed == [2767, 2768, 2767], "incomplete output journal")
    print(f"Matched {sum(completed):,} completed lines across three layouts with {build}. "
          "Rejected six cross-file swaps and four other journal edits per layout.", flush=True)
    print(f"Checked five original byte streams per layout with {build}. Rejected {rejected_bytes} "
          f"transfer and lookup edits and {rejected_streams} allocation, search and reply edits.", flush=True)
    print(f"Observed 134 short-circuit tests and 1,144 timeline markers per layout with {build}. "
          f"Found {changed} adjacent swaps preserving both projections, {tied} at equal ticks.", flush=True)
    print(f"Matched all 379 lookup records to the shared log. Rejected {crossings} delayed exits "
          f"and {local_timeline.malformed()} malformed markers.", flush=True)
    print(f"Checked 26 bounds tests and 66 destructor conditions per layout with {build}. "
          f"Rejected {bad} altered records and {repeated} duplicated tests.", flush=True)
    print(f"Checked 262 decisions at 11 guard sites on 35 calls per layout in three layouts with {build}. "
          f"Rejected {rejected} altered guard logs.", flush=True)
    return records, sites, other


def prepare(directory, work):
    source = transfer_capture.prepare(directory, work)
    harness = (directory / "table_cases.c").read_text()
    prepared = header_capture.prepare(directory, source, harness)
    return local_capture.prepare(directory, *prepared)


def capture(work: Path, sanitize: bool, *, readback=False, before_build=None):
    """Return process records for immediate replay. Only the guards are exported here."""
    rows, owners = arena_capture.inputs(work)
    commands = table_cases_c.inputs(rows).splitlines()[1:]
    with tempfile.TemporaryDirectory(prefix="table-guards-") as tmp:
        directory = Path(tmp)
        code, fixture = prepare(directory, work)
        records, _, _ = run(directory, rows, owners, commands, code, fixture, sanitize,
                            readback=readback, before_build=before_build)
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", type=Path, required=True)
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    capture(args.history, args.sanitize)
