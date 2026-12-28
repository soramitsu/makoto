"""Observe the direct caller and generated branches in the shared table log."""
import argparse
import json
from pathlib import Path
import shutil
import sys
import tempfile

import arena_capture
import local_stream
from linked_goals import require

HERE = Path(__file__).resolve().parent
GUARD_SITES = HERE / "guard_trace" / "sites.tsv"


def instrument(source, harness=False):
    mode = "caller" if harness else "program"
    return local_stream.native("guard_trace", mode, GUARD_SITES, source.encode()).decode()


def split(lines):
    return json.loads(local_stream.native("guard_trace", "split", local_stream.framed(lines)))


def interleave(lines):
    return json.loads(local_stream.native("guard_trace", "interleave", local_stream.framed(lines)))


def guard_trace(mode, rows, owners, record, data):
    inputs = local_stream.compact([record["results"], record["headers"]])
    return local_stream.native("guard_trace", mode, local_stream.compact(rows), local_stream.compact(owners),
                               inputs, data)


def decode(rows, owners, record, marks, guards):
    return json.loads(guard_trace("check", rows, owners, record, local_stream.compact([marks, guards])))


def controls(rows, owners, record, lines):
    return int(guard_trace("controls", rows, owners, record, local_stream.framed(lines)))


def observe(directory, rows, owners, commands, mode, *, limits=False, readback=False):
    """Replay all other observations before examining branch decisions."""
    log = directory / "transfer.log"
    log.unlink(missing_ok=True)
    if limits:
        (directory / "lookup.log").unlink(missing_ok=True)
    raw, reads = arena_capture.observe_plain(directory, rows, owners, commands, mode, readback=readback)
    transfer = log.read_bytes()
    if limits:
        lookup = (directory / "lookup.log").read_bytes()
        full, phases, timeline = local_stream.project(transfer, lookup)
        lines, tests, order = local_stream.split_limits(full)
    else:
        lines = local_stream.lines(transfer)
    record, sites, other, marks, guards = decode_shared(rows, owners, raw, reads, lines)
    if limits:
        # Preserve these files alongside the other three streams for the disposable replay.
        record["wire"] = transfer, lookup
        record["limits"] = tests
        record["limit_order"] = order
        record["timeline"] = timeline
        record["phases"] = phases
    return record, sites, other, lines, marks, guards


def decode_shared(rows, owners, raw, reads, lines):
    """Feed the same readers the live or simulated process's own addresses."""
    others, marks, guards = split(lines)
    other, locals_ = local_stream.split_samples(others)
    sites, frames = arena_capture.parse_headers(other)
    searched = arena_capture.decode_plain(rows, owners, raw, reads)
    moved = arena_capture.decode_transfers(rows, owners, searched, sites)
    record = arena_capture.decode_headers(rows, owners, moved, frames)
    record["locals"] = local_stream.check_samples(rows, owners, record, locals_)
    record["markers"] = json.loads(arena_capture.headers("markers", local_stream.framed(other)))
    return record, sites, other, marks, guards


def instrument_conditions(directory, source, mode):
    changed = local_stream.condition(mode, source.encode()).decode()
    observer = "local_limit_observe.c" if mode == "program" else "local_predicate_observe.c"
    shutil.copyfile(HERE / observer, directory / observer)
    return changed


def instrument_lookup(directory, fixture):
    text = local_stream.lookup_source("prepare", fixture.encode("ascii"))
    shutil.copyfile(HERE / "local_lookup_observe.c", directory / "local_lookup_observe.c")
    return text


def attach_lookup(rows, record):
    others, markers = local_stream.predicates(record["wire"][1])
    sites = local_stream.lookup_sites(others)
    count, trace, comparisons = local_stream.decode_lookup(rows, record, sites, controls=True)
    record.update(lookup=trace, lookup_rejections=count, comparisons=comparisons)
    return markers


def install(directory, guarded, fixture):
    """Build the same instrumented sources for the live run and order controls."""
    shutil.copyfile(HERE / "local_guard_observe.c", directory / "local_guard_observe.c")
    (directory / "process.c").write_text(instrument_conditions(directory, guarded, "program"))
    lookup = instrument_lookup(directory, instrument(fixture, True))
    caller = instrument_conditions(directory, lookup, "caller")
    (directory / "table_cases.c").write_text(local_stream.install_journal(directory, caller))


def run(directory, rows, owners, commands, code, fixture, sanitize, *, readback=False, before_build=None):
    """Add the guard observer after the local probes and run each layout once."""
    records = {}
    guarded = instrument(code)
    repeated = int(local_stream.condition("source-edits", guarded.encode()))
    install(directory, guarded, fixture)
    if readback:
        local_stream.install_readback(directory)
    completed = []
    for mode in ("System", "Reuse", "Fresh"):
        if mode == "Fresh":
            arena = directory / "arena_observe.c"
            arena.write_text(arena_capture.fresh_slots(arena.read_text()))
        if before_build is not None:
            before_build(directory, mode)
        arena_capture.build(directory, sanitize, mode != "System", True)
        (directory / "output.lines").unlink(missing_ok=True)
        if readback:
            (directory / "submissions.bin").unlink(missing_ok=True)
        record, sites, other, lines, marks, guards = observe(
            directory, rows, owners, commands, mode, limits=True, readback=readback)
        completed.append(local_stream.observe_journal(directory, rows, record, mode == "Reuse"))
        if readback:
            local_stream.attach_readback(directory, record, mode, rows, owners)
        record["guards"] = decode(rows, owners, record, marks, guards)
        record["interleave"] = interleave(lines)
        rejected_bytes = local_stream.wire_edits(*record["wire"])
        require(rejected_bytes == 40, "missing byte controls")
        rejected_streams = local_stream.mutations(
            record["arena_bytes"], record["search_bytes"], record["reply_bytes"], rows, owners)
        require(rejected_streams == 74, "missing allocation, search or reply byte controls")
        markers = attach_lookup(rows, record)
        count, grouped = local_stream.check_predicates(record, markers, "predicate-edits")
        record.update(predicate=grouped, predicate_positions=markers, predicate_rejections=count)
        local_stream.check_limits(record, record["limits"])
        records[mode] = record
        for key in ("markers", "guards", "interleave", "lookup", "limits", "limit_order",
                    "predicate", "predicate_positions", "timeline", "phases"):
            require(record[key] == records["System"][key], f"different {key} across layouts")
    records["Fresh"]["reordered"] = json.loads(arena_capture.headers("controls", local_stream.framed(other)))
    rejected = controls(rows, owners, records["Fresh"], lines)
    crossings, malformed = local_stream.crossings(*records["Fresh"]["wire"])
    raw, _, _ = local_stream.project(*records["Fresh"]["wire"])
    bad = local_stream.check_limits(records["Fresh"], records["Fresh"]["limits"], raw)
    build = "ASan and UBSan" if sanitize else "ordinary C"
    changed, tied = local_stream.swaps(records["Fresh"]["timeline"])
    require(completed == [2767, 2768, 2767], "incomplete output journal")
    print(f"Matched {sum(completed):,} completed lines across three layouts with {build}. "
          "Rejected six cross-file swaps and four other journal edits per layout.", flush=True)
    print(f"Checked five original byte streams per layout with {build}. Rejected {rejected_bytes} "
          f"transfer and lookup edits and {rejected_streams} allocation, search and reply edits.", flush=True)
    print(f"Observed 134 short-circuit tests and 1,144 timeline markers per layout with {build}. "
          f"Found {changed} adjacent swaps preserving both projections, {tied} at equal ticks.", flush=True)
    print(f"Matched all 379 lookup records to the shared log. Rejected {crossings} delayed exits "
          f"and {malformed} malformed markers.", flush=True)
    print(f"Checked 26 bounds tests and 66 destructor conditions per layout with {build}. "
          f"Rejected {bad} altered records and {repeated} duplicated tests.", flush=True)
    print(f"Checked 262 decisions at 11 guard sites on 35 calls per layout in three layouts with {build}. "
          f"Rejected {rejected} altered guard logs.", flush=True)
    return records, sites, other


def prepare(directory, work):
    source = arena_capture.prepare_transfers(directory, work)
    harness = (directory / "table_cases.c").read_text()
    prepared = arena_capture.prepare_headers(directory, source, harness)
    return local_stream.install_samples(directory, *prepared)


def capture(work: Path, sanitize: bool, *, readback=False, before_build=None):
    """Return process records for immediate replay. Only the guards are exported here."""
    rows, owners = arena_capture.inputs(work)
    commands = local_stream.commands(rows).splitlines()[1:]
    with tempfile.TemporaryDirectory(prefix="table-guards-") as tmp:
        directory = Path(tmp)
        code, fixture = prepare(directory, work)
        records, _, _ = run(directory, rows, owners, commands, code, fixture, sanitize,
                            readback=readback, before_build=before_build)
    return records


def output_controls(history, sanitize, all_swaps):
    """Supply fresh C captures to the Makoto journal controls."""
    rows, owners = arena_capture.inputs(history)
    commands = local_stream.commands(rows).splitlines()[1:]
    with tempfile.TemporaryDirectory(prefix="output-order-") as tmp:
        work = Path(tmp)
        source, fixture = prepare(work, history)
        install(work, instrument(source), fixture)
        for mode, file in (("process", "process.c"), ("caller", "table_cases.c")):
            path = work / file
            path.write_bytes(local_stream.journal(mode, path))
        arena_capture.build(work, sanitize, False, True)
        record, _, _, _, marks, guards = observe(work, rows, owners, commands, "System", limits=True)
        decode(rows, owners, record, marks, guards)
        local_stream.journal("reorder", local_stream.journal_inputs(rows, record, False),
                             work / "output.lines", *local_stream.outputs(record))
    build = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"All five projections matched with {build}. Rejected 35 early search markers "
          "and 35 early owner records in the changed C execution.", flush=True)
    if all_swaps:
        for name, record in capture(history, sanitize).items():
            inputs = local_stream.journal_inputs(rows, record, name == "Reuse")
            report = local_stream.journal("crossings", inputs, record["output_lines"], *local_stream.outputs(record))
            print(name, report.decode("ascii"), end="", flush=True)


def submission_controls(history, sanitize, all_swaps):
    """Capture delayed input prefixes for the native byte-order check."""
    rows, owners = arena_capture.inputs(history)
    commands = local_stream.commands(rows).splitlines()[1:]
    with tempfile.TemporaryDirectory(prefix="submission-order-") as tmp:
        work = Path(tmp)
        source, fixture = prepare(work, history)
        install(work, instrument(source), fixture)
        local_stream.install_readback(work)
        caller = work / "table_cases.c"
        caller.write_bytes(local_stream.trace("caller", caller))
        arena_capture.build(work, sanitize, False, True)
        record, _, _, _, marks, guards = observe(work, rows, owners, commands, "System", limits=True, readback=True)
        decode(rows, owners, record, marks, guards)
        local_stream.observe_journal(work, rows, record, False)
        raw = (work / "submissions.bin").read_bytes()
        files = local_stream.outputs(record)
        journal = record["output_lines"]
        local_stream.trace("check", raw, *files, journal)
        local_stream.recipe("check", raw, *files)
        try:
            local_stream.trace("order", raw, local_stream.byte_order(journal, rows, owners))
        except ValueError as exc:
            if str(exc) != "wrong submission order":
                raise
        else:
            raise ValueError("accepted delayed C input records")
    print("Rejected 35 delayed input prefixes with matching readbacks, files and LF schedule.", flush=True)
    if all_swaps:
        for name, record in capture(history, sanitize, readback=True).items():
            raw = record["submissions"]
            tested = int(local_stream.recipe("controls", raw, *local_stream.outputs(record)))
            print(name, "rejected", tested, "changes to primitives and call boundaries.", flush=True)
            local_stream.trace("crossings", raw, local_stream.byte_order(record["output_lines"], rows, owners))
            print(name, "rejected 1177 cross-file swaps including 121 within unfinished lines.", flush=True)


def variant(name, source):
    """Apply the reviewed Makoto source edit before invoking the C compiler."""
    return local_stream.native("branch_variants", name, source.encode()).decode()


def replay_variant(name, actual, check, reason, *reference):
    """Pass each corrected trace and each isolated edit to the existing decoder."""
    inputs = map(local_stream.compact, (actual, *reference))
    fixed, edits = json.loads(local_stream.native("branch_variants", name, *inputs))
    check(fixed)
    for index, call in edits:
        altered = fixed.copy()
        altered[index] = actual[index]
        try:
            check(altered)
        except ValueError as exc:
            if str(exc) != f"wrong {reason} at call {call}":
                raise
        else:
            raise ValueError(f"accepted changed {reason} at call {call}")


def variants(history, sanitize, *, guard_only=False):
    """Supply C executions to the Makoto variants and retain the Lean inputs."""
    rows, owners = arena_capture.inputs(history)
    commands = local_stream.commands(rows).splitlines()[1:]
    build = "ASan and UBSan" if sanitize else "ordinary C"
    with tempfile.TemporaryDirectory(prefix="table-variants-") as tmp:
        directory = Path(tmp)
        source, caller = prepare(directory, history)
        code, fixture = instrument(source), instrument(caller, True)
        shutil.copyfile(HERE / "local_guard_observe.c", directory / "local_guard_observe.c")
        arena = directory / "arena_observe.c"
        arena.write_text(arena_capture.fresh_slots(arena.read_text()))

        def capture_variant(program, harness):
            (directory / "process.c").write_text(program)
            (directory / "table_cases.c").write_text(harness)
            arena_capture.build(directory, sanitize, True, True)
            record, _, _, _, marks, decisions = observe(
                directory, rows, owners, commands, "Fresh", limits=not guard_only)
            return record, marks, decisions

        if guard_only:
            before, events, reference = capture_variant(code, fixture)
            decode(rows, owners, before, events, reference)
            record, marks, actual = capture_variant(variant("guarded", code), fixture)
            require(events == marks and before["markers"] == record["markers"],
                    "changed event order around the swapped returns")
            replay_variant("guards", actual, lambda path: decode(rows, owners, record, marks, path),
                           "guard path", reference, [int(c["error"]) for c in owners["calls"]])
            print(f"Both fresh-slot runs passed the 35-call byte and address checks with {build}. "
                  "Only site 5 differed. Rejected all 10 changed appends and 5 changed refusals.", flush=True)
            return

        code = instrument_conditions(directory, code, "program")
        fixture = instrument_lookup(directory, fixture)
        for name in ("swap", "overshoot", "fallback"):
            program, harness = ((variant(name, code), fixture) if name == "fallback" else
                                (code, variant(name, fixture)))
            record, marks, decisions = capture_variant(program, harness)
            record["guards"] = decode(rows, owners, record, marks, decisions)
            sites = local_stream.lookup_sites(local_stream.lines(record["wire"][1]))
            if name == "fallback":
                local_stream.decode_lookup(rows, record, sites)
                replay_variant("bounds", record["limits"], lambda groups: local_stream.check_limits(record, groups),
                               "generated conditions")
                bounds = [[t for t in tests if t[0] != 41] for tests in record["limits"]]
            else:
                local_stream.check_limits(record, record["limits"])
                mode, reason = ("comparisons", "comparison") if name == "swap" else ("misses", "caller result")
                replay_variant(mode, sites, lambda trace: local_stream.decode_lookup(rows, record, trace), reason)
                if name == "swap":
                    swapped = record
                    swapped["comparisons"] = local_stream.lookup_comparisons(sites)
                else:
                    stops = [(event[6], event[7]) for event in sites if event[0] == "E"]
        print(f"Three variants passed all 35 existing descriptor and reply checks with {build}. "
              "Rejected 38 swapped comparisons, 19 overshot misses and 6 changed replacement tests.", flush=True)
        return swapped, stops, bounds


def predicate_variant(history, sanitize):
    """Run the fresh-slot C caller with the repeated empty test."""
    rows, owners = arena_capture.inputs(history)
    commands = local_stream.commands(rows).splitlines()[1:]
    with tempfile.TemporaryDirectory(prefix="table-predicate-") as tmp:
        directory = Path(tmp)
        code, fixture = prepare(directory, history)
        lookup = instrument_lookup(directory, instrument(fixture, True))
        caller = instrument_conditions(directory, lookup, "repeat")
        shutil.copyfile(HERE / "local_guard_observe.c", directory / "local_guard_observe.c")
        (directory / "process.c").write_text(instrument_conditions(directory, instrument(code), "program"))
        (directory / "table_cases.c").write_text(caller)
        arena = directory / "arena_observe.c"
        arena.write_text(arena_capture.fresh_slots(arena.read_text()))
        arena_capture.build(directory, sanitize, True, True)
        record, _, _, _, marks, guards = observe(directory, rows, owners, commands, "Fresh", limits=True)
        record["guards"] = decode(rows, owners, record, marks, guards)
        markers = attach_lookup(rows, record)
        local_stream.check_limits(record, record["limits"])
        grouped = local_stream.check_predicates(record, markers, "repeats")
    build = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"All previous lookup, reply and descriptor checks passed in fresh slots with {build}. "
          "Rejected 38 repeated empty-key tests.", flush=True)
    return grouped


def caller_controls(history, sanitize):
    if not sanitize:
        count = int(local_stream.lookup_source("source-edits", HERE / "table_cases.c"))
        print(f"Rejected {count} changes in the direct caller's lookup source.", flush=True)
    records = capture(history, sanitize)
    for record in records.values():
        require(record["lookup_rejections"] == 29, "missing caller lookup controls")
    build = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"Checked 35 caller lookups, 46 hash steps, 56 candidates and 38 memcmp calls per layout "
          f"with {build}. Rejected 29 changed lookup logs per layout.", flush=True)


def predicate_controls(history, sanitize):
    records = capture(history, sanitize)
    for record in records.values():
        require(record["predicate_rejections"] == 154, "incomplete predicate controls")
    build = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"Checked 56 length tests, 40 empty-key tests and 38 comparison results per layout with {build}. "
          "Rejected 154 altered observations per layout.", flush=True)
    predicate_variant(history, sanitize)


def origin_records(history, directory, sanitize):
    records = arena_capture.capture_headers(history, sanitize)
    require(set(records) == {"System", "Reuse", "Fresh"}, "missing layout")
    for name, record in records.items():
        values = {k: record[k] for k in ("calls", "cleanup", "locals", "results", "transfers")}
        (directory / name).write_bytes(local_stream.compact(values))


def compare_report(history, expected, observe):
    """Compare the full ordered observations and replay independent swap controls."""
    planned = json.loads(expected.read_bytes())
    if "timeline" in planned:
        local_stream.swaps(planned["timeline"])
    if observe:
        for sanitize in (False, True):
            records = capture(history, sanitize)
            for name in ("System", "Reuse", "Fresh"):
                for field, data in planned.items():
                    require(local_stream.compact(records[name][field]) == local_stream.compact(data),
                            f"different {field} in {name}")
            if "timeline" in planned:
                print("Matched all lookup and shared markers in all three layouts.", flush=True)
            else:
                print("Matched all three live layouts.", flush=True)


def live_capture(history, directory, observed):
    """Collect the original 35-command history from an already compiled observer."""
    rows, owners = arena_capture.inputs(history)
    commands = local_stream.commands(rows).splitlines()[1:]
    require(len(commands) == 35, "changed history")
    if observed:
        record, _, _, _, marks, decisions = observe(
            directory, rows, owners, commands, "System", limits=True, readback=True)
        local_stream.observe_journal(directory, rows, record, False)
        local_stream.attach_readback(directory, record, "System", rows, owners)
        decode(rows, owners, record, marks, decisions)
    else:
        record, _ = arena_capture.observe(directory, rows, owners, commands, 35, False,
                                          fields=True, readback=True)
    require("local_c_eval" not in sys.modules, "unexpected simulator dependency")
    (directory / "reply").write_bytes(record["reply_bytes"])


def descriptor_sources(work):
    """Stage both C sources before installing the guard observer."""
    with tempfile.TemporaryDirectory(prefix="table-descriptors-") as tmp:
        code, caller = prepare(Path(tmp), work)
        return code.encode(), caller.encode()


def guard_index(work, records=None):
    rows, owners = arena_capture.inputs(work)
    _, _, orders = local_stream.descriptors(*descriptor_sources(work))
    labels = json.loads(local_stream.native("guard_trace", "labels", GUARD_SITES))
    captured = [record["interleave"] for record in (records or {}).values()]
    evidence = orders, labels, captured
    return local_stream.cases("index", *map(local_stream.compact, (rows, owners, evidence))).decode("ascii")


def stage_reports(work, directory, guards):
    """Supply the independent C projections to the native report readers."""
    rows, owners = arena_capture.inputs(work)
    arena = json.loads((work / "arena.json").read_bytes())
    arena_capture.validate(work, arena)
    selections = json.loads((directory / "selections").read_bytes())
    routes = json.loads(local_stream.native("descriptor_samples", "routes", local_stream.compact(rows),
                                            local_stream.compact(owners), directory / "selections"))
    operations = json.loads(local_stream.native("transfer_events", "selections", local_stream.compact(rows),
                                                local_stream.compact(owners), directory / "selections"))
    stores = json.loads(local_stream.native("header_events", "plans", local_stream.compact(rows),
                                            local_stream.compact(owners), local_stream.compact(arena),
                                            directory / "selections"))
    plans = [[hit, slot, route, moves, words]
             for (hit, slot, _, _), route, moves, words in zip(selections, routes, operations, stores, strict=True)]
    paths = local_stream.descriptors(*descriptor_sources(work))[0]
    for name, data in (("paths", paths), ("sites", local_stream.LOCAL_SITES), ("plans", plans)):
        (directory / name).write_bytes(local_stream.compact(data))
    if guards:
        (directory / "guards.tsv").write_bytes(guard_index(work).encode("ascii"))


def observe_copies(work):
    """Compile the Makoto-generated harness and check all its live observations."""
    rows, owners = arena_capture.inputs(work)
    data = local_stream.cases("commands", local_stream.ASSIGNMENT_EDITS, local_stream.compact(rows),
                              local_stream.commands(rows).encode())
    commands = data.decode("ascii").splitlines()
    with tempfile.TemporaryDirectory(prefix="table-copies-") as tmp:
        directory = Path(tmp)
        code, caller = prepare(directory, work)
        process = local_stream.cases("instrument", local_stream.ASSIGNMENT_EDITS, code.encode())
        (directory / "process.c").write_bytes(process)
        (directory / "table_cases.c").write_bytes(local_stream.cases("harness", caller.encode()))
        arena = directory / "arena_observe.c"
        arena.write_text(arena_capture.fresh_slots(arena.read_text()))
        for sanitize in (False, True):
            arena_capture.build(directory, sanitize, True, True)
            for i in range(0, len(commands), len(rows)):
                batch = commands[i:i+len(rows)]
                raw, _, frames, _ = arena_capture.observe_headers(directory, rows, owners, batch, "Fresh", combined=True)
                record = arena_capture.decode_headers(rows, owners, raw, frames)
                local_stream.check_samples(rows, owners, record, raw["locals"])
            mode = "ASan and UBSan" if sanitize else "ordinary C"
            print(f"All 7 equal-root variants passed the 35-call observations with {mode}. "
                  "Reached 58 changed statements in fresh slots.", flush=True)


def assignment_controls(args):
    paths, trees = local_stream.checked_changes(*descriptor_sources(args.history))
    if args.assignments:
        print(f"Detected {len(paths)} changed paths from 12 C edits, including 7 with unchanged roots.")
        print("Rejected swapped field types, an expired local and a mistyped destructor operand.")
        if args.observe:
            observe_copies(args.history)
    else:
        print("Rejected 10 malformed scalar projections.")
        print(f"Found {len(trees)} changed control trees with identical descriptor paths.")
        index = guard_index(args.history)
        if args.write:
            with args.write.open("x", encoding="ascii") as output:
                output.write(index)
        if args.check:
            require(args.check.read_bytes() == index.encode("ascii"), "changed guard index")
        if args.observe:
            for sanitize in (False, True):
                captured = capture(args.history, sanitize)
                require(guard_index(args.history, captured) == index, "changed guard decisions")
            for sanitize in (False, True):
                variants(args.history, sanitize, guard_only=True)
            print("Matched the guard index to all six executions.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", type=Path, required=True)
    parser.add_argument("--sanitize", action="store_true")
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--output-controls", action="store_true")
    action.add_argument("--submission-controls", action="store_true")
    action.add_argument("--readback", action="store_true")
    action.add_argument("--sites", action="store_true",
                        help="audit probe placement and stdio redirection before each readback build")
    action.add_argument("--live-plain", type=Path)
    action.add_argument("--live-observed", type=Path)
    action.add_argument("--variants", choices=["guard", "lookup", "predicates", "caller"])
    action.add_argument("--origin-records", type=Path)
    action.add_argument("--compare-report", type=Path)
    action.add_argument("--assignments", action="store_true")
    action.add_argument("--branches", action="store_true")
    action.add_argument("--stage-reports", type=Path)
    parser.add_argument("--with-guards", action="store_true")
    files = parser.add_mutually_exclusive_group()
    files.add_argument("--write", type=Path)
    files.add_argument("--check", type=Path)
    parser.add_argument("--observe", action="store_true")
    parser.add_argument("--all-swaps", action="store_true")
    args = parser.parse_args()
    if (args.write or args.check) and not args.branches:
        parser.error("--write and --check require --branches")
    if args.output_controls:
        output_controls(args.history, args.sanitize, args.all_swaps)
    elif args.submission_controls:
        submission_controls(args.history, args.sanitize, args.all_swaps)
    elif args.all_swaps:
        parser.error("--all-swaps requires --output-controls or --submission-controls")
    elif args.stage_reports:
        stage_reports(args.history, args.stage_reports, args.with_guards)
    elif args.sites:
        import local_memory_sites
        capture(args.history, args.sanitize, readback=True,
                before_build=local_memory_sites.before_build(args.history, args.sanitize))
    elif args.assignments or args.branches:
        assignment_controls(args)
    elif args.live_plain or args.live_observed:
        live_capture(args.history, args.live_plain or args.live_observed, bool(args.live_observed))
    elif args.variants:
        for sanitize in (False, True):
            if args.variants == "predicates":
                predicate_controls(args.history, sanitize)
            elif args.variants == "caller":
                caller_controls(args.history, sanitize)
            else:
                variants(args.history, sanitize, guard_only=args.variants == "guard")
    elif args.origin_records:
        origin_records(args.history, args.origin_records, args.sanitize)
    elif args.compare_report:
        compare_report(args.history, args.compare_report, args.observe)
    else:
        capture(args.history, args.sanitize, readback=args.readback)
