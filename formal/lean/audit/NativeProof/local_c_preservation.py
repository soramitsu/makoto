"""Replay paired direct C evaluations and check their logical and live library effects."""

import argparse
from collections import Counter
import copy
import itertools
import json
import os
from pathlib import Path
import subprocess
import tempfile

import arena_capture
from local_c_eval import Execution
from local_c_memory import Memory, OBJECT_CONSTANTS, OBJECT_TYPES, PRIVATE, Streams, pack
import local_guard_capture
import local_memory_sites as sites
import local_stream
from linked_goals import native_tool, require


NAMES = {"stderr": 65, "plain.search": 80, "stdout": 82, "transfer.log": 84, "lookup.log": 76}


def modeled(calls, outputs, expected, rows, owners):
    """Pass interpreter writes to the replay tools without inventing a readback."""
    raw = b"".join(local_stream.HEADER.pack(ord(op), 0, NAMES[name], len(data)) + data
                   for op, name, data in calls)
    lines, order = json.loads(local_stream.native("simulated_streams", "writes", raw))
    try:
        local_stream.recipe("check", raw, *outputs)
    except ValueError as exc:
        if str(exc) != "wrong stdio primitive or call boundary":
            raise
        raise ValueError("modeled write boundaries differ") from exc
    journal = lines.encode()
    local_stream.journal("check", journal, expected, *outputs)
    local_stream.trace("destinations", order.encode(), local_stream.byte_order(journal, rows, owners))


def check_streams(history, files, operations=None):
    """Collect the two process images separately, retaining each process's own addresses."""
    require(files.keys() == NAMES.keys() and all(type(v) in (bytes, bytearray) for v in files.values()),
            "expected exactly five simulated byte streams")
    rows, owners = arena_capture.inputs(history)
    outputs = tuple(bytes(files[k]) for k in NAMES)
    arena, search, replies, shared, lookup = outputs
    local_stream.replies(replies, rows)
    reuse = arena.startswith(b"B ")
    base, calls, fields = local_stream.arena(arena, local_stream.owner_lines(owners, len(rows)), reuse, True)
    cleanup = calls.pop()
    arena_capture.replay(rows, owners, calls, {len(rows): cleanup}, base, fields)
    raw = dict(calls=calls, cleanup=[cleanup], fields=fields)
    searches = local_stream.search(search)
    full, phases, timeline = local_stream.project(shared, lookup)
    lines, limits, order = local_stream.split_limits(full)
    record, _, _, marks, guards = local_guard_capture.decode_shared(rows, owners, raw, searches, lines)
    record["guards"] = local_guard_capture.decode(rows, owners, record, marks, guards)
    local_stream.check_limits(record, limits)
    observations, predicates = local_stream.predicates(lookup)
    record["lookup"] = local_stream.decode_lookup(rows, record, local_stream.lookup_sites(observations))
    grouped = local_stream.check_predicates(record, predicates)
    record.update(limits=limits, limit_order=order, timeline=timeline, phases=phases,
                  predicate=grouped, predicate_positions=predicates)

    # Reuse native executables, regenerating the independent plans for each run.
    env = os.environ.copy()
    for name in ("local_origins", "lookup_index", "evaluation_index", "assignment_cases",
                 "payload_trace", "observer_stream", "descriptor_paths", "descriptor_samples",
                 "local_probes", "guard_trace"):
        if not env.get(name.upper()):
            env[name.upper()] = str(native_tool(name))
    driver = Path(__file__).with_name("local_reports.sh")
    plan = subprocess.check_output(
        ["bash", driver, "--evaluation", "--history", history, "--expected"], env=env)
    keys = ("lookup", "limits", "limit_order", "timeline", "predicate", "predicate_positions",
            "phases", "markers", "calls", "cleanup", "fields", "guards", "transfers", "locals")
    data = {key: record[key] for key in keys}
    data.update(raw_searches=searches, lookup_lines=local_stream.lines(lookup), shared=full)
    summary = local_stream.native("simulated_streams", "summary", plan.strip(), local_stream.compact(data))
    if operations is not None:
        tags = local_stream.journal("schedule", local_stream.journal_inputs(rows, record, reuse))
        modeled(operations, outputs, tags, rows, owners)
    return json.loads(summary)


def live_streams(history, commands, plain, observed, sanitize):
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
    local_stream.trace("check", raw, *files.values(), journal)
    local_stream.trace("order", raw, local_stream.byte_order(journal, rows, owners))
    local_stream.recipe("check", raw, *files.values())
    by_tag = {tag: name for name, tag in NAMES.items()}
    operations = [(bytes([op]), by_tag[tag], data) for op, _, tag, data in local_stream.entries(raw)
                  if op != ord("o")]
    summary = check_streams(history, files, operations)
    return replies, [(op, name) for op, name, _ in operations], summary


def compare(before, after):
    for i, (a, b) in enumerate(itertools.zip_longest(before, after), 1):
        if a != b:
            raise ValueError(f"evaluation {i} changed from {str(a)[:120]} to {str(b)[:120]}")


def pair(history, trees, commands, live, reverse, reuse):
    plain, observed = trees
    replies, operations, counts = live
    left = Execution(plain, plain, commands, reverse=reverse, reuse=reuse)
    right = Execution(observed, plain, commands, reverse=reverse, reuse=reuse)
    original = left.run()
    require(not left.probes, "a baseline evaluation was erased")
    files = right.run()
    compare(left.events, right.events)
    require(left.memory.objects == {p: v for p, v in right.memory.objects.items() if p < PRIVATE},
            "final object bytes or initialization masks differ")
    require(left.memory.slots == {p: v for p, v in right.memory.slots.items() if p < PRIVATE},
            "pointer identities differ in final objects")
    require(original == {k: files[k] for k in ("stdout", "stderr")}, "changed original output")
    require(original["stdout"] == replies, "replies differ from live executions")
    compare(operations, [(op, dest) for op, dest, _ in right.streams.calls])
    require(check_streams(history, files, right.streams.calls) == counts,
            "interpreted streams disagree with live coverage")
    events = Counter(e[0] for e in left.events)
    require(events["update-read"] == events["update-write"] > 0, "lost update")
    require(right.memory.stats["overlaps"] and right.memory.stats["one_past"]
            and bool(right.memory.stats["reuses"]) == reuse, "missing alias cases")
    require(sum(right.extra_reads.values()) == right.memory.stats["added_reads"],
            "unclassified observer read of original storage")
    return dict(reverse=reverse, reuse=reuse, public=len(left.events), events=events,
                added_loads=right.extra_reads,
                extra=right.probes, memory=right.memory.stats, displaced=right.relocated)


def controls(plain, observed, commands):
    """Require failures even for differences which leave all five files unchanged."""
    total = 0

    def reject(message, operation):
        nonlocal total
        try:
            operation()
        except ValueError as err:
            require(message in str(err), f"unexpected rejection {err}")
            total += 1
        else:
            raise ValueError(f"accepted control for {message}")

    m = Memory(lambda *_: None, False)
    p = m.new("a", 8, False, initial=b"abcdefgh")
    q = m.new("b", 8, True)
    m.write(q+1, m.read(p+1, 3, True, "load"), True, "store")
    reject("indeterminate", lambda: m.read(q, 2, True, "load"))
    reject("cross-domain", lambda: m.write(p+1, b"b", True, "store"))
    reject("depends", lambda: m.read(q+1, 1, False, "load"))
    reject("misaligned", lambda: m.read(p+1, 4, True, "load", "int"))
    reject("out of bounds", lambda: m.read(p+8, 1, True, "load"))
    reject("out of bounds", lambda: m.plus(p+1, 8))
    reject("overlapping", lambda: m.library("memcpy", [p+2, p, 6], False))
    reject("lifetime", lambda: m.end(p, True))
    reject("unexpected observer", lambda: m.library("free", [p], True))
    require(m.library("memcmp", [p, p, 8], False) == 0, "self-comparison")
    m.library("memmove", [p, p+8, 0], False)
    m.library("memmove", [p+2, p, 6], False)
    require(m.read(p, 8, False, "load") == b"ababcdef", "lost snapshot on forward overlap")
    m.library("memmove", [p, p+2, 6], False)
    require(m.read(p, 8, False, "load") == b"abcdefef", "lost snapshot on reverse overlap")
    io = Streams(m, "5")
    reject("unterminated", lambda: io.string(p, True))
    reject("consumed input", lambda: io.call("scanf", [b"%zu", p], True))
    reject("original stream", lambda: io.call("output_fputc", [65, 2], True))
    reject("unsupported format", lambda: io.call("output_fprintf", [2, b"%n", p], False))
    m.end(p, False)
    reject("lifetime", lambda: m.read(p, 1, True, "load"))
    a, b = ("load", p, b"a"), ("load", p+1, b"a")
    for changed in ([a], [b, a], [a, a], [a, b, b], [a, ("load", p+1, b"b")]):
        reject("evaluation", lambda: compare([a, b], changed))
    # A pointer embedded in a copied record must keep the old identity.
    # Reuse the exact same address and leave its numeric bytes untouched.
    reuse = Memory(lambda *_: None, True)
    old = reuse.library("calloc", [1, 8], False)
    record = reuse.new("record", 24, False, initial=bytes(24))
    reuse.write(record, pack(old, "void *"), False, "store")
    reuse.library("memmove", [record+8, record, 16], False)
    require(reuse.read(record+8, 8, True, "load", "void *") == old, "lost copied pointer")
    reuse.library("free", [old], False)
    new = reuse.library("calloc", [1, 8], False)
    require(new == old and new.generation != old.generation, "missing address reuse")
    reject("identity", lambda: reuse.read(record+8, 8, True, "load", "void *"))
    reject("identity", lambda: reuse.read(old, 1, True, "load"))
    reject("identity", lambda: reuse.library("free", [old], False))
    reuse.write(record, pack(new, "void *"), False, "store")
    reuse.write(record, pack(new, "void *")[:1], False, "store")
    reject("identity", lambda: reuse.read(record, 8, False, "load", "void *"))
    reuse.library("free", [new], False)

    # Change actual tree fragments after the independent syntax check.
    # A second load of the same value, or a change of prefix to postfix,
    # can preserve every output file. Neither can preserve evaluation.
    prefix = "1\n"+commands.splitlines()[1]+"\n"

    def ast_nodes(node):
        yield node
        for nested in node.get("inner", ()):
            yield from ast_nodes(nested)

    def prefix_run(modify=None):
        machine = Execution(observed, plain, prefix)
        if modify is not None:
            params, body = machine.functions["main"]
            body = copy.deepcopy(body)
            modify(body)
            machine.functions["main"] = params, body
        return machine.run(), machine.events

    def duplicate(body):
        count = next(n for n in ast_nodes(body)
                     if n.get("castKind") == "LValueToRValue"
                     and n["inner"][0].get("referencedDecl", {}).get("name") == "count")
        body["inner"].insert(-1, count)

    def postfix(body):
        loop = next(n for n in body["inner"] if n["kind"] == "ForStmt")
        step = loop["inner"][3]
        require(step["opcode"] == "++" and not step["isPostfix"], "review row update")
        step["isPostfix"] = True

    reference, events = prefix_run()
    for modify in (duplicate, postfix):
        streams, changed = prefix_run(modify)
        require(streams == reference, "control changed output files")
        reject("evaluation", lambda: compare(events, changed))

    # A probe tries to store back a byte through the actual pointer operand
    # of lookup_read. Start a separate invocation before any file effects.
    def aliased_write():
        machine = Execution(observed, plain, prefix)
        params, body = machine.functions["lookup_read"]
        decl = body["inner"][0]
        read = next(n for n in ast_nodes(decl) if n.get("opcode") == "*")
        store = dict(kind="BinaryOperator", type=read["type"], opcode="=",
                     inner=[read, dict(kind="IntegerLiteral", type=read["type"], value="7")])
        machine.functions["lookup_read"] = params, dict(body, inner=[decl, store])
        ptr = machine.memory.new("key", 1, False, initial=bytes([7]))
        machine.invoke("lookup_read", [0, ptr], True)

    reject("cross-domain", aliased_write)
    return total


def source_tree(directory, observed):
    """Compile the native layout checks and retain Clang's original declaration objects."""
    files = [directory / "table_cases.c"]
    observer = directory / "local_output_observe.c"
    if observer.is_file():
        files.append(observer)
    checks, source = json.loads(local_stream.native("object_layout", "assertions", OBJECT_TYPES, *files))
    subprocess.run(["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-DCAPTURE_PAYLOADS",
                    "-DCAPTURE_ARENA", "-DCAPTURE_ARENA_FIELDS", "-x", "c", "-fsyntax-only", "-"],
                   input=source, text=True, cwd=directory, check=True)
    unit = sites.clang_unit(directory)
    parsed = sites.parse_unit(unit, observed=observed)
    declarations = unit["inner"]
    selected = local_stream.native("object_layout", "select", OBJECT_TYPES, local_stream.compact(declarations),
                                   local_stream.compact(parsed.reached), OBJECT_CONSTANTS)
    indices, counts = json.loads(selected)
    return [declarations[i] for i in indices], parsed, dict(counts, layout_assertions=checks)


def check(history, sanitize=False, *, reverse=False, reuse=False):
    rows, _ = arena_capture.inputs(history)
    commands = local_stream.commands(rows)
    with tempfile.TemporaryDirectory(prefix="table-c-trees-") as temp:
        p, q = sites.prepare_sources(Path(temp), history, readback=True)
        plain, left, original = source_tree(p, False)
        observed, right, measured = source_tree(q, True)
        _, _, reads = sites.check(left, right, reuse=False, readback=True)
        stats = dict(plain=original, observed=measured, projection=dict(reads))
        live = live_streams(history, commands, p, q, sanitize)
    result = dict(trees=stats, live=live[2], operations=len(live[1]), sanitized=sanitize,
                  controls=controls(plain, observed, commands))
    result["paired"] = pair(history, (plain, observed), commands, live, reverse, reuse)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", type=Path, required=True)
    parser.add_argument("--sanitize", action="store_true", help="instrument both live binaries with ASan/UBSan")
    parser.add_argument("--reverse", action="store_true", help="evaluate call arguments right to left")
    parser.add_argument("--reuse", action="store_true", help="recycle freed simulated calloc addresses")
    args = parser.parse_args()
    print(json.dumps(check(args.history, args.sanitize, reverse=args.reverse, reuse=args.reuse),
                     indent=2, sort_keys=True))
