"""Check allocation addresses in one shared table heap, including immediate reuse."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import payload_observe
from retry_c import exact, require
import table_cases_c
from wide_reserve import PROCESS

HERE = Path(__file__).resolve().parent
STRIDE = 384
EXTENT = 80 * STRIDE


def inputs(work):
    rows = json.loads((work / "table_cases.json").read_bytes())
    owners = json.loads((work / "payload_owners.json").read_bytes())
    payload_observe.validate(rows, owners)
    return rows, owners


def segment(live, events, grants, drops, base):
    """Process a call or a cleanup in order, checking owners before removing them."""
    plan = [("A", i, size) for i, size in grants if i] + [("F", i, None) for i in drops]
    require(type(events) is list and len(events) == len(plan), "wrong arena event count")
    for event, (kind, serial, size) in zip(events, plan, strict=True):
        require(type(event) is list and len(event) == 4 and all(type(x) is int for x in event[1:]),
                "bad arena event")
        tag, owner, addr, length = event
        require(tag == kind and owner == serial, "wrong arena event or serial")
        require(addr > 0 and addr % 8 == 0 and length > 0 and addr + length <= 2**64,
                "bad aligned arena range")
        if tag == "F":
            require(live.get(owner) == (addr, length), "wrong live range on release")
            del live[owner]
            continue
        require(owner not in live and size == length, "wrong arena grant")
        require(all(addr + length <= p or p + n <= addr for p, n in live.values()),
                "overlapping live allocations")
        if base is not None:
            occupied = {p for p, _ in live.values()}
            first = next((p for p in range(base, base + EXTENT, STRIDE) if p not in occupied), None)
            require(addr == first and length <= STRIDE, "wrong arena slot")
        live[owner] = (addr, length)


def replay(rows, owners, calls, cleanups, base):
    live = {}
    for n in range(len(calls) + 1):
        if n:
            row, call = rows[n-1], owners["calls"][n-1]
            grants = [(call["key"], len(row["key"])), (call["value"], len(row["value"] or [])),
                      (call["grant"], call["request"])]
            releases = call["retired"] + call["inside"] + call["caller"]
            segment(live, calls[n-1], grants, releases, base)
        if n in cleanups:
            # Each cleanup belongs to a separate run stopped at that prefix.
            remaining = live.copy()
            segment(remaining, cleanups[n], [], owners["cleanup"][n], base)
            require(not remaining, "arena cleanup leaked an allocation")


def validate(work: Path, portable):
    """Recheck a portable trace using the exported Core inputs and C owner ledger."""
    rows, owners = inputs(work)
    require(type(portable) is dict and set(portable) == {"calls", "cleanup"}, "wrong arena trace fields")
    calls, cleanups = portable["calls"], portable["cleanup"]
    require(type(calls) is list and len(calls) == len(rows) and
            type(cleanups) is list and len(cleanups) == len(rows) + 1, "wrong arena prefix count")
    replay(rows, owners, calls, dict(enumerate(cleanups)), STRIDE)


def controls(work, portable):
    # Owner 9 is freed at call 7. Owner 11 gets the very same byte at call 8.
    # Substituting the old release leaves both address and extent unchanged.
    stale = portable["calls"][6][2]
    cleanup = portable["cleanup"][8]
    position = next(i for i, event in enumerate(cleanup) if event[1] == 11)
    require(stale[1] == 9 and stale[2:] == cleanup[position][2:], "missing address reuse control")
    edits = [
        (("cleanup", 8, position), stale, "wrong arena event or serial"),
        (("calls", 0, 0, 1), True, "bad arena event"),
        (("calls", 0, 0, 0), "F", "wrong arena event or serial"),
        (("calls", 0, 0, 2), 0, "bad aligned arena range"),
        (("calls", 0, 0, 2), STRIDE + 1, "bad aligned arena range"),
        (("calls", 2, 0, 2), 2**64 - 8, "bad aligned arena range"),
        (("calls", 3, 0, 2), STRIDE + 8, "overlapping live allocations"),
        (("calls", 3, 0, 2), STRIDE * 3, "wrong arena slot"),
        (("calls", 3, 0, 3), 1, "wrong arena grant"),
        (("calls", 0, 1, 2), STRIDE * 2, "wrong live range on release"),
        (("calls", 0, 1, 3), 2, "wrong live range on release"),
        (("cleanup", 0), [stale], "wrong arena event count"),
        (("cleanup", 35), [], "wrong arena event count"),
        (("cleanup", 35), portable["cleanup"][35][::-1], "wrong arena event or serial"),
    ]
    for path, value, message in edits:
        bad = deepcopy(portable)
        target = bad
        for key in path[:-1]:
            target = target[key]
        require(not exact(target[path[-1]], value), f"ineffective arena control {path}")
        target[path[-1]] = value
        try:
            validate(work, bad)
        except ValueError as exc:
            if str(exc) != message:
                raise
        else:
            raise ValueError(f"accepted changed arena trace at {path}")
    return len(edits)


def build(directory, sanitize, reuse):
    flags = ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-DCAPTURE_PAYLOADS", "-DCAPTURE_ARENA"]
    if reuse:
        flags.append("-DREUSE_ARENA")
    if sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    subprocess.run([*flags, "table_cases.c", "-o", "observe"], cwd=directory, check=True)


def observe(directory, rows, owners, commands, n, reuse):
    data = "\n".join([str(n), *commands[:n]]) + "\n"
    run = subprocess.run([directory / "observe"], cwd=directory, input=data, text=True, capture_output=True)
    require(run.returncode == 0, f"arena C run failed at prefix {n}, exit code {run.returncode}")
    table_cases_c.compare(rows[:n], run.stdout.splitlines())
    lines = iter(run.stderr.splitlines())
    base = None
    if reuse:
        header = re.fullmatch(r"B ([0-9]+) ([0-9]+)", next(lines, ""))
        require(header and int(header[2]) == EXTENT, "bad arena preamble")
        base = int(header[1])
        require(base > 0 and base % 8 == 0 and base + EXTENT <= 2**64, "bad arena extent")
    records, groups = [], []
    for line in lines:
        if line.startswith("{"):
            records.append(json.loads(line))
            groups.append([])
        else:
            event = re.fullmatch(r"([AF]) ([0-9]+) ([0-9]+) ([0-9]+)", line)
            require(event and groups, "malformed arena observer output")
            groups[-1].append([event[1], int(event[2]), int(event[3]), int(event[4])])
    final = {key: owners[key][n] for key in ("cleanup", "payload_cleanup")}
    require(exact(records, owners["calls"][:n] + [final]), f"changed C owners through prefix {n}")
    cleanup = groups.pop()
    replay(rows, owners, groups, {n: cleanup}, base)
    return dict(calls=groups, cleanup=[cleanup]), base


def capture(work: Path, sanitize: bool):
    """Only the first result is portable. The others contain process addresses."""
    source = (work / "process.c").read_bytes()
    require(sha256(source).hexdigest() == PROCESS, "review C before measuring address reuse")
    rows, owners = inputs(work)
    commands = table_cases_c.inputs(rows).splitlines()[1:]
    with tempfile.TemporaryDirectory(prefix="table-arena-") as tmp:
        directory = Path(tmp)
        (directory / "process.c").write_bytes(source)
        for name in ("table_cases.c", "payload_observe.c", "arena_observe.c"):
            shutil.copyfile(HERE / name, directory / name)
        build(directory, sanitize, False)
        system, _ = observe(directory, rows, owners, commands, len(rows), False)
        build(directory, sanitize, True)
        portable = dict(calls=[], cleanup=[])
        for n in range(len(rows) + 1):
            raw, base = observe(directory, rows, owners, commands, n, True)
            # Translate the aligned slab into one common non-null address range.
            groups = [[[op, serial, addr - base + STRIDE, size] for op, serial, addr, size in segment]
                      for segment in raw["calls"] + raw["cleanup"]]
            portable["cleanup"].append(groups.pop())
            if n:
                require(exact(groups[:-1], portable["calls"]), f"changed address schedule at prefix {n}")
                portable["calls"].append(groups[-1])
    validate(work, portable)
    rejected = controls(work, portable)
    mode = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"Matched system allocations and {len(rows)+1} shared arena prefixes with {mode}. "
          f"Rejected {rejected} altered address traces.", flush=True)
    return portable, system, raw
