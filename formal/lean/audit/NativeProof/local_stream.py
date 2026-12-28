"""Check the raw bytes of the search, allocation and table reply streams."""
from functools import lru_cache
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from linked_goals import native_tool, require

STRIDE = 384
EXTENT = 80 * STRIDE
ASSIGNMENT_EDITS = Path(__file__).with_name("assignment_cases") / "edits.tsv"
LOCAL_CATALOG = Path(__file__).with_name("local_probes") / "sites.tsv"
LOCAL_SITES = [(fn, anchor, when, int(site), expr, "" if guard == "-" else guard)
               for fn, anchor, when, site, expr, guard in
               (row.split("\t") for row in LOCAL_CATALOG.read_text(encoding="ascii").splitlines())]


def compact(record):
    return json.dumps(record, separators=(",", ":"), allow_nan=False).encode("ascii")


def native(name, mode, *sources):
    tool = os.environ.get(name.upper()) or native_tool(name)
    with tempfile.TemporaryDirectory(prefix="local-stream-") as tmp:
        paths = []
        for i, source in enumerate(sources):
            if isinstance(source, (bytes, bytearray)):
                path = Path(tmp) / str(i)
                path.write_bytes(source)
                source = path
            paths.append(source)
        run = subprocess.run([tool, mode, *paths], capture_output=True)
    if run.returncode == 1 and not run.stdout:
        raise ValueError(run.stderr.decode("utf-8").strip() or f"invalid {name} input for {mode}")
    run.check_returncode()
    return run.stdout


@lru_cache(maxsize=32)
def _commands(data):
    return native("table_replay", "inputs", data).decode("ascii")


def commands(rows):
    return _commands(compact(rows))


def journal(mode, *sources):
    return native("output_journal", mode, *sources)


def trace(mode, *sources):
    return native("submission_trace", mode, *sources)


def recipe(mode, *sources):
    return native("submission_plan", mode, *sources)


def cases(mode, *inputs):
    return native("assignment_cases", mode, *inputs)


@lru_cache(maxsize=1)
def descriptors(code, caller):
    return json.loads(native("descriptor_paths", "project", code, caller))


@lru_cache(maxsize=1)
def checked_changes(code, caller):
    edits = cases("sources", ASSIGNMENT_EDITS, code, caller)
    inverted = native("branch_variants", "guard", code)
    projections = native("descriptor_paths", "variants", code, caller, edits, inverted)
    return json.loads(cases("check", ASSIGNMENT_EDITS, projections))


def install_samples(directory, code, fixture):
    program = native("local_probes", "process", LOCAL_CATALOG, code.encode())
    caller = native("local_probes", "caller", LOCAL_CATALOG, fixture.encode())
    shutil.copyfile(LOCAL_CATALOG.parent.parent / "local_observe.c", directory / "local_observe.c")
    (directory / "process.c").write_bytes(program)
    (directory / "table_cases.c").write_bytes(caller)
    return program.decode(), caller.decode()


def split_samples(lines):
    wire = "".join(line + "\n" for line in lines).encode()
    return json.loads(native("local_probes", "split", wire))


def samples(mode, rows, owners, record, groups, *args):
    data = {k: record[k] for k in ("calls", "tables", "queries", "transfers", "results", "searches")}
    data["locals"] = groups
    return native("descriptor_samples", mode, compact(rows), compact(owners), compact(data), *args)


def check_samples(rows, owners, record, groups):
    samples("verify", rows, owners, record, groups)
    return groups


# This transport also serves the independent synthetic C callers. Only the
# Makoto reader decodes the raw five-byte headers from an execution.
HEADER = struct.Struct("<BBBH")
FILES = b"APRTL"
WRITES = b"pstb"


def entries(raw):
    return [(op, fd, tag, bytes.fromhex(data)) for op, fd, tag, data in json.loads(trace("entries", raw))]


def request(channel, line, start=0, stop=255):
    return HEADER.pack(start, stop, ord(channel), len(line)+1) + line + b"\n"


@lru_cache(maxsize=16)
def _predicted_calls(request):
    # The refusal controls reuse the same predicted lines across mutations.
    return tuple((op, tag, data) for op, _, tag, data in entries(recipe("expand", request)))


def expand(requests):
    return list(_predicted_calls(b"".join(requests)))


def byte_order(journal, rows, owners):
    return trace("schedule", journal, compact(rows), compact(owners))


def install_readback(directory):
    path = directory / "local_output_observe.c"
    path.write_bytes(trace("install", path))
    source = Path(__file__).with_name("local_submission_observe.c")
    shutil.copyfile(source, directory / source.name)


def attach_readback(directory, record, name, rows, owners):
    raw = (directory / "submissions.bin").read_bytes()
    files = outputs(record)
    journal = record["output_lines"]
    words, counts = json.loads(trace("check", raw, *files, journal))
    recipe("check", raw, *files)
    trace("order", raw, byte_order(journal, rows, owners))
    extra = int(name == "Reuse")
    require(counts == {"w": 2, "a": 1591, "c": 1593, "p": 5066+extra, "s": 954, "t": 3839},
            "review stdio operation counts")
    record["submissions"] = raw
    print(name, "checked", len(words), "stdio operations", dict(sorted(counts.items())), flush=True)


def install_journal(directory, fixture):
    source = journal("prepare", fixture.encode()).decode()
    shutil.copyfile(Path(__file__).with_name("local_output_observe.c"), directory / "local_output_observe.c")
    return source


def outputs(record):
    return (record["arena_bytes"], record["search_bytes"], record["reply_bytes"], *record["wire"])


def journal_inputs(rows, record, reuse):
    keys = ("phases", "timeline", "probes", "reads", "calls", "fields", "cleanup")
    return compact([[row["op"] for row in rows], *(record[key] for key in keys), reuse])


def observe_journal(directory, rows, record, reuse):
    raw = (directory / "output.lines").read_bytes()
    tags = journal("observe", journal_inputs(rows, record, reuse), raw, *outputs(record))
    record["output_lines"] = raw
    return len(tags)


def lines(raw):
    """Frame both complete runs and the shorter transfer-only C variants."""
    return native("observer_stream", "lines", raw).decode("ascii").splitlines()


def search(raw):
    return json.loads(native("observer_stream", "search", raw))


def project(transfer, lookup):
    body, phases, timeline = json.loads(native("observer_stream", "project", transfer, lookup))
    return body.splitlines(), phases, timeline


def condition(mode, *inputs):
    return native("condition_capture", mode, *inputs)


def framed(lines):
    return ("\n".join(lines) + "\n").encode("ascii")


def split_limits(lines):
    remaining, groups, order = json.loads(condition("limits", framed(lines)))
    return remaining.splitlines(), groups, order


def check_limits(record, groups, lines=None):
    data = compact([record[k] for k in ("results", "searches", "headers", "guards", "locals")])
    if lines is None:
        condition("check-limits", data, compact(groups))
    else:
        return int(condition("limit-edits", data, compact(groups), framed(lines)))


def predicates(lookup):
    body, markers = json.loads(condition("predicates", lookup))
    return body.splitlines(), markers


def check_predicates(record, markers, mode="check-predicates"):
    data = compact([record["lookup"], record["headers"]])
    return json.loads(condition(mode, data, compact(markers)))


def lookup_source(mode, source):
    package = Path(__file__).with_name("caller_lookup")
    names = {"prepare": "probes.jsonl", "source-edits": "edits.jsonl"}
    inputs = [package / "prelude.c.inc"]
    if mode in names:
        inputs.append(package / names[mode])
    return native("caller_lookup", mode, source, *inputs).decode("ascii")


def lookup_sites(lines):
    return json.loads(native("caller_lookup", "parse", framed(lines)))


def lookup_comparisons(sites):
    return json.loads(native("caller_lookup", "comparisons", compact(sites)))


def decode_lookup(rows, record, sites, *, controls=False):
    keys = ("headers", "locals", "queries", "searches", "tables", "probes", "results", "guards")
    facts = compact([rows, *(record[key] for key in keys)])
    mode = "controls" if controls else "check"
    return json.loads(native("caller_lookup", mode, facts, compact(sites)))


def crossings(transfer, lookup):
    return json.loads(native("observer_stream", "crossings", transfer, lookup))


def swaps(timeline):
    return json.loads(native("observer_stream", "swaps", compact(timeline)))


def wire_edits(transfer, lookup):
    return int(native("observer_stream", "wire-edits", transfer, lookup))


def replies(raw: bytes, rows):
    """Keep table_replay's independent value checks before comparing the exact spelling."""
    requests = []
    if rows:
        observed = native("table_replay", "proof-lines", native("observer_stream", "lines", raw))
        requests = json.loads(native("table_replay", "compare", compact(rows), observed))
    expected = native("observer_stream", "answers", compact(rows), compact(requests))
    require(raw == expected, "noncanonical table reply")
    return expected


def owner_lines(owners, n):
    return native("observer_stream", "owners", compact(owners), compact(n))


def arena(raw, expected, reuse, fields):
    return json.loads(native("observer_stream", "arena", raw, expected, bytes((reuse, fields))))


def mutations(arena_bytes, search_bytes, reply_bytes, rows, owners):
    expected = owner_lines(owners, len(rows))
    canonical = replies(reply_bytes, rows)
    return int(native("observer_stream", "stream-edits", arena_bytes, search_bytes, reply_bytes,
                      expected, canonical))
