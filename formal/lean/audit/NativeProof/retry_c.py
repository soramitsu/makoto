"""Replay retry and failure-free interpreter inputs in fresh generated C processes."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from wide_reserve import PROCESS

OPS = ("put", "delete", "undo")
STATE = ("buckets", "capacity", "history")
OUTPUT = (*STATE, "attempts", "reply")
LEDGER = ("requests", "live_nodes", "new_nodes", "freed_nodes")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def exact(x, y):
    # Python equality conflates true with 1 and false with 0.
    return json.dumps(x, allow_nan=False, sort_keys=True) == json.dumps(y, allow_nan=False, sort_keys=True)


def inputs(rows, *, clean=False):
    count = 23 if clean else 83
    require(type(rows) is list and len(rows) == count, f"expected {count} interpreter calls")
    lines = [str(len(rows))]
    for i, row in enumerate(rows):
        require(type(row) is dict and set(row) == {*OUTPUT, "op", "key", "value", "fail_at"},
                f"unexpected interpreter fields at {i}")
        fail = row["fail_at"]
        require(type(fail) is int and 0 <= fail <= 8, f"bad denial index at {i}")
        require(not clean or fail == 0, f"unexpected clean refusal at {i}")
        replies = ("error",) if fail else ("put",) if row["op"] == "put" else ("yes", "no")
        require(row["reply"] in replies, f"wrong reply at {i}")
        values = [OPS.index(row["op"]), fail]
        for field in ("key", "value"):
            data = row[field]
            require(type(data) is list and len(data) <= 32 and all(type(b) is int and 0 <= b < 256 for b in data),
                    f"bad {field} at {i}")
            values.extend([len(data), *data])
        bytes(row["key"]).decode("utf-8")
        lines.append(" ".join(map(str, values)))
    return "\n".join(lines) + "\n"


def check_ledger(rows, events, *, clean=False):
    require(type(events) is list and len(events) == len(rows), "incomplete allocation ledger")
    previous = [[], [], [], []], [0, 0, 0, 0], []
    nodes = []
    serial = 0
    refusals = 0
    pending = []
    for i, (row, actual) in enumerate(zip(rows, events, strict=True)):
        require(type(actual) is dict and set(actual) == set(LEDGER), f"bad ledger fields at {i}")
        requests = actual["requests"]
        require(type(requests) is list and all(type(n) is int and n > 0 for n in requests),
                f"invalid request sizes at {i}")
        require(exact(len(requests), row["attempts"]), f"wrong attempt count at {i}")
        op = row["op"]
        fail = row["fail_at"]
        state = tuple(row[k] for k in STATE)
        args = op, row["key"], row["value"]
        if fail:
            require(fail == len(pending) + 1 == len(requests), f"skipped or repeated refusal at {i}")
            require(exact(state, previous), f"failed operation changed the store at {i}")
            pending.append((args, requests))
            refusals += 1
        elif not clean:
            require(pending == [(args, requests[:n]) for n in range(1, len(requests) + 1)],
                    f"refused calls differ from the successful retry at {i}")
            pending.clear()
        previous = state

        # The 72-byte requests are boxes. Only successful requests acquire
        # identities. Match allocator observations to the stack discipline.
        granted = requests[:-1] if fail else requests
        born = []
        if 72 in granted:
            require(granted.count(72) == 1 and op != "undo", f"unexpected node requests at {i}")
            serial += 1
            born = [serial]
        if fail:
            freed = born
        elif op == "undo":
            freed, nodes = nodes[:1], nodes[1:]
        else:
            require(born, f"missing history node at {i}")
            freed, nodes = [], born + nodes
        require(exact(actual["new_nodes"], born) and exact(actual["freed_nodes"], freed)
                and exact(actual["live_nodes"], nodes) and len(nodes) == len(row["history"]),
                f"incorrect node lifetimes at {i}")
    require(refusals == (0 if clean else 60) and not pending and not nodes, "incomplete retry sequence")
    require(serial == (11 if clean else 17), "wrong number of issued identities")


def successful_trace(rows, events):
    """Renumber the boxes that entered the history, skipping failed allocations and discards."""
    inputs(rows)
    check_ledger(rows, events)
    successes, expected, tokens = [], [], {}
    for row, event in zip(rows, events, strict=True):
        if row["fail_at"]:
            continue
        successes.append(row)
        for old in event["new_nodes"]:
            tokens[old] = len(tokens) + 1
        mapped = {"requests": event["requests"]}
        for key in ("new_nodes", "live_nodes", "freed_nodes"):
            mapped[key] = [tokens[n] for n in event[key]]
        expected.append(mapped)
    require(len(successes) == 23 and len(tokens) == 11, "missing successful retry operations")
    return successes, expected


def compare(rows, lines, expected=None):
    events = []
    for i, (row, line) in enumerate(zip(rows, lines, strict=True)):
        actual = json.loads(line)
        require(type(actual) is dict and set(actual) == {*OUTPUT, *LEDGER}, f"bad C output at {i}")
        for field in OUTPUT:
            require(exact(actual[field], row[field]), f"C and Core differ at {i} in {field}")
        events.append({k: actual[k] for k in LEDGER})
    check_ledger(rows, events, clean=expected is not None)
    if expected is not None:
        for i, (actual, success) in enumerate(zip(events, expected, strict=True)):
            require(exact(actual, success), f"clean allocation trace differs from retry at {i}")
    return events


def observation_controls(rows, lines, expected=None):
    # The request prefix on a refusal is checked at its successful retry.
    controls = [
        (1, "freed_nodes", [], "incorrect node lifetimes at 1"),
        (1, "new_nodes", [True], "incorrect node lifetimes at 1"),
        (6, "requests", [True], "invalid request sizes at 6"),
        (12, "new_nodes", [1], "incorrect node lifetimes at 12"),
        (59, "live_nodes", [1], "incorrect node lifetimes at 59"),
        (62, "requests", [1, 2], "refused calls differ from the successful retry at 63"),
        (68, "capacity", [1, 3, 1, 1], "C and Core differ at 68 in capacity"),
        (67, "history", [], "C and Core differ at 67 in history"),
        (27, "buckets", [[], [], [], []], "C and Core differ at 27 in buckets"),
        (1, "reply", "yes", "C and Core differ at 1 in reply"),
    ] if expected is None else [
        (0, "new_nodes", [2], "incorrect node lifetimes at 0"),
        (1, "live_nodes", [1, 2], "incorrect node lifetimes at 1"),
        (2, "freed_nodes", [1], "incorrect node lifetimes at 2"),
        (12, "new_nodes", [12], "incorrect node lifetimes at 12"),
        (13, "requests", [1, 2], "clean allocation trace differs from retry at 13"),
        (14, "capacity", [1, 3, 1, 1], "C and Core differ at 14 in capacity"),
        (14, "history", [], "C and Core differ at 14 in history"),
        (14, "buckets", [[], [], [], []], "C and Core differ at 14 in buckets"),
        (22, "reply", "yes", "C and Core differ at 22 in reply"),
    ]
    for i, field, replacement, reason in controls:
        changed = lines.copy()
        record = json.loads(lines[i])
        require(not exact(record[field], replacement), f"unchanged {field} control at {i}")
        record[field] = replacement
        changed[i] = json.dumps(record)
        try:
            compare(rows, changed, expected)
        except ValueError as error:
            if str(error) != reason:
                raise
        else:
            raise ValueError(f"accepted changed {field} at {i}")


def replay(process, rows, sanitize, expected=None):
    raw = process.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == PROCESS, "review changed process C before allocator replay")
    clean = expected is not None
    data = inputs(rows, clean=clean)
    with tempfile.TemporaryDirectory(prefix="retry-c-") as tmp:
        work = Path(tmp)
        harness = work / "retry_execution.c"
        shutil.copyfile(Path(__file__).with_name(harness.name), harness)

        def execute(source, sanitized=False):
            (work / "process.c").write_bytes(source)
            flags = ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]
            if sanitized:
                flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
            subprocess.run([*flags, harness.name, "-o", "retry"], cwd=work, check=True)
            args = [work / "retry"]
            if clean:
                args.append("--clean")
            return subprocess.run(args, cwd=work, input=data, text=True, capture_output=True)

        run = execute(raw, sanitize)
        require(not run.returncode and not run.stderr, f"allocation replay failed: {run.stderr}")
        lines = run.stdout.splitlines()
        events = compare(rows, lines, expected)
        observation_controls(rows, lines, expected)

        # Omit cleanup after a denied insertion, lose the old head on failed
        # undo, or leak the first popped head in the clean run.
        source = harness.read_text(encoding="utf-8").splitlines()
        site, = (i for i, line in enumerate(source, 1) if line.strip() == "CHECK(owners.count == live);")
        controls = [
            (b"mk_drop_mk_box_mk_s0(&(v42));", b"(void)v42;", 1),
            (b"(*v0).f1 = v15;", b"(*v0).f1 = NULL;", 59),
        ] if not clean else [
            (b"mk_drop_mk_box_mk_s0(&(v7));", b"(void)v7;", 2),
        ]
        for before, after, row in controls:
            require(raw.count(before) == 1, f"review changed cleanup site {before!r}")
            changed = execute(raw.replace(before, after))
            message = f"retry row {row} line {site}: owners.count == live\n"
            require(changed.returncode == 1 and changed.stderr == message
                    and changed.stdout.splitlines()[:row] == lines[:row],
                    f"missing ownership counterexample for {before!r}: {changed.stderr}")
        return events


def check(process: Path, rows: list, sanitize: bool) -> list:
    return replay(process, rows, sanitize)


def check_clean(process: Path, clean: list, original_rows: list, original_events: list, sanitize: bool) -> list:
    """Check a new run against every successful step and request of the retry run."""
    successes, expected = successful_trace(original_rows, original_events)
    require(exact(clean, successes), "clean Core calls differ from successful retries")
    return replay(process, clean, sanitize, expected)
