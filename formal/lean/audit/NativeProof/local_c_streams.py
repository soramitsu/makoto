"""Check all five logical output files from the direct-table C interpreter.

Decode the simulated addresses as one process, then compare the entire
ordered marker sequence to the plan derived from the history. Return
counts only. No reference execution or host file addresses are needed.
"""
from pathlib import Path

import arena_capture
import header_capture
import local_capture
import local_evaluation_report
import local_guard_capture
import local_limit_capture
import local_lookup_capture
import local_output
import local_predicate_capture
import local_submission_capture as submission
import local_submission_plan
import local_stream
import local_timeline
import local_wire
import plain_capture
from retry_c import require
import transfer_capture


NAMES = {"stderr": 65, "plain.search": 80, "stdout": 82, "transfer.log": 84, "lookup.log": 76}


def modeled(calls, outputs, expected, rows, owners):
    # No hook or readback is synthesized. Compare the modeled writes to
    # recipes and to the independent schedule including unfinished lines.
    submitted = {d: [] for d in NAMES.values()}
    pending = {d: bytearray() for d in submitted}
    journal, order = bytearray(), bytearray()
    for op, name, data in calls:
        if op in (b"a", b"w", b"c"):
            continue
        d = NAMES[name]
        submitted[d].append((ord(op), data))
        order.extend(bytes([d])*len(data))
        pending[d].extend(data)
        if data.endswith(b"\n"):
            journal.append(d)
            journal.extend(pending[d])
            pending[d].clear()
    require(not any(pending.values()), "pending output after final flush")
    require(submitted == local_submission_plan.plan(outputs), "modeled write boundaries differ")
    local_output.check(journal, expected, outputs)
    submission.check_destinations(order, submission.byte_order(journal, rows, owners))


def check(history: Path, files: dict[str, bytes], operations=None) -> dict:
    names = ("stdout", "stderr", "plain.search", "transfer.log", "lookup.log")
    require(set(files) == set(names) and all(type(files[k]) in (bytes, bytearray) for k in names),
            "expected exactly five simulated byte streams")
    replies, arena, search, shared, lookup = (bytes(files[k]) for k in names)
    rows, owners = arena_capture.inputs(history)
    local_stream.replies(replies, rows)
    expected = local_stream.owner_lines(owners, len(rows))
    base, calls, fields = local_stream.arena(arena, expected, arena.startswith(b"B "), True)
    cleanup = calls.pop()
    arena_capture.replay(rows, owners, calls, {len(rows): cleanup}, base, fields)
    raw = dict(calls=calls, cleanup=[cleanup], fields=fields)
    searches = local_stream.search(search)
    record = plain_capture.decode(rows, owners, raw, searches)

    # Keep the original positions before projecting out the lookup markers,
    # bounds tests, branches and samples. Several sites share the same tick.
    local_wire.read(shared, lookup)
    lookup_lines = local_wire.lines(lookup)
    timeline, phases = local_timeline.partition(local_wire.lines(shared))
    local_timeline.match_lookup(lookup_lines, phases)
    guarded, limits = local_limit_capture.split(timeline)
    samples, marks, guards = local_guard_capture.split(guarded)
    outer, groups = local_capture.split(samples)
    sites, headers = header_capture.parse(outer)
    record = transfer_capture.decode(rows, owners, record, sites)
    record = header_capture.decode(rows, owners, record, headers)
    record["locals"] = local_capture.decode(rows, owners, record, groups)
    record["guards"] = local_guard_capture.decode(rows, owners, record, marks, guards)
    local_limit_capture.check(record, limits)

    # Reconstruct the independent caller lookup, including the positions
    # where short circuiting skipped either a test or a comparison.
    observations, predicates = local_predicate_capture.parse(lookup_lines)
    operands = local_lookup_capture.parse(observations)
    record["lookup"] = local_lookup_capture.decode(rows, record, operands)
    for result, path in zip(record["lookup"], record["guards"], strict=True):
        require(path[-1] == (11, result[6]), "caller hit disagrees with simulated guard")
    local_predicate_capture.check(record, predicates)
    record.update(limits=limits, limit_order=local_limit_capture.order(timeline),
                  timeline=local_timeline.collect(timeline), phases=phases,
                  predicate=local_predicate_capture.grouped(predicates), predicate_positions=predicates,
                  markers=header_capture.markers(outer))
    _, planned = local_evaluation_report.render(history)
    for field, value in planned.items():
        require(record[field] == value, f"wrong simulated {field}")

    if operations is not None:
        modeled(operations, tuple(files[k] for k in NAMES), local_output.schedule(rows, record, False),
                rows, owners)
    return dict(calls=len(calls), arena_events=sum(map(len, calls)) + len(cleanup),
                descriptors=sum(map(len, fields)), searches=len(searches), lookups=len(lookup_lines),
                predicates=len(predicates), guards=sum(map(len, guards)), limits=sum(map(len, limits)),
                transfers=sum(map(len, record["transfers"])), locals=sum(map(len, groups)),
                shared=len(timeline) + sum(map(len, phases)))


def live(history, commands, plain, observed, sanitize):
    """Compare two fresh binaries. Process-specific addresses are decoded separately."""
    rows, owners = arena_capture.inputs(history)
    inputs = commands.splitlines()[1:]

    def run(directory, readback):
        arena_capture.build(directory, sanitize, False, fields=True)
        raw, _ = arena_capture.observe(directory, rows, owners, inputs, len(rows),
                                       False, fields=True, readback=readback)
        return raw

    replies = run(plain, False)["reply_bytes"]
    capture = run(observed, True)
    standard = {"stdout": capture["reply_bytes"], "stderr": capture["arena_bytes"]}
    files = {k: standard[k] if k in standard else (observed/k).read_bytes() for k in NAMES}
    require(files["stdout"] == replies, "live reply bytes changed")
    raw = (observed/"submissions.bin").read_bytes()
    journal = (observed/"output.lines").read_bytes()
    outputs = tuple(files.values())
    submission.check(raw, outputs, journal)
    submission.check_order(raw, submission.byte_order(journal, rows, owners))
    local_submission_plan.check(raw, outputs)
    by_tag = {tag: name for name, tag in NAMES.items()}
    operations = [(bytes([op]), by_tag[tag], data) for op, _, tag, data in submission.entries(raw)
                  if op != ord("o")]
    summary = check(history, files, operations)
    return replies, [(op, name) for op, name, _ in operations], summary
