"""Check a second call and final destruction after a refused first insertion.

Predict the empty-table path from the two commands. Only concrete addresses
come from the process. Compare five byte streams, their stdio interleaving
and the allocator journal in the instrumented build. Ordinary builds expose
the same public reply, owner, field and allocation records.
"""
import argparse
from collections import Counter
from pathlib import Path
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory, TemporaryFile
from typing import NamedTuple

import arena_capture
from local_c_direct_live import REFUSALS, checked_files
import local_stream
import local_submission_capture as capture
import local_submission_plan as recipe
import local_wire
from retry_c import require


# Each acceptance setting exercises both empty flags independently. Both
# settings select all four hash buckets between them. The last removal
# repeats the eight-byte key from the longest first-row refusal.
SUCCESS = ((0, [], []), (0, [1], []), (0, [], [255]), (0, [3], [1, 2]),
           (2, [], []), (2, [2], []), (2, [], [0]), (2, *REFUSALS[-1]))
REFUSED = ((1, [], []), (1, [1], []), (1, [], [255]), (1, [3], [1, 2]))
MISS = ((0, [], None), (1, [3], None), (2, REFUSALS[-1][0], None))
SECOND = SUCCESS + REFUSED + MISS


class Call(NamedTuple):
    words: list
    key: list
    value: list | None
    slot: int
    reply: dict
    owner: dict
    serial: int


def predict(command, serial):
    refused, key, value = command
    insert = value is not None
    words = [int(insert), refused]
    ids = []
    for payload in (key, value):
        if payload is None:
            ids.append(None)
        else:
            words.extend([len(payload), *payload])
            serial += int(bool(payload))
            ids.append(serial if payload else 0)
    slot = 0
    for x in key:
        slot = (3 * slot + x) % 4
    error = insert and refused == 1
    stores = insert and not error
    serial += int(stores)
    storage, capacity = [0]*4, [0]*4
    contents = [[] for _ in range(4)]
    owners = [[] for _ in range(4)]
    if stores:
        storage[slot], capacity[slot] = serial, 1
        contents[slot].append([key, value])
        owners[slot].append(ids)
    reply = dict(attempts=int(insert), requests=[48] if insert else [],
                 reply="error" if error else "ok", previous=None, buckets=contents, capacity=capacity)
    drops = [i for i in ids if i]
    owner = dict(key=ids[0], value=ids[1], request=48 if insert else 0,
                 grant=storage[slot], error=error, previous=None,
                 inside=drops if error else [], caller=[] if insert else drops,
                 retired=[], buckets=owners, storage=storage)
    return Call(words, key, value, slot, reply, owner, serial)


class Output(NamedTuple):
    stdout: bytes
    stderr: bytes
    transfer: bytes = b""
    search: bytes = b""
    lookup: bytes = b""
    journal: bytes = b""
    submissions: bytes = b""


def run_pair(directory, calls, observed):
    data = "2\n" + "".join(" ".join(map(str, c.words))+"\n" for c in calls)
    with TemporaryDirectory(dir=directory) as tmp, TemporaryFile(dir=tmp) as out, TemporaryFile(dir=tmp) as err:
        subprocess.run([directory / "observe"], cwd=tmp, input=data.encode("ascii"), stdout=out, stderr=err,
                       check=True)
        out.seek(0)
        err.seek(0)
        logs = ("transfer.log", "plain.search", "lookup.log", "output.lines", "submissions.bin")
        return Output(out.read(), err.read(), *((Path(tmp)/name).read_bytes() for name in logs if observed))


def public(calls, output, reuse):
    require(output.stdout == b"".join(local_stream.compact(c.reply)+b"\n" for c in calls),
            "wrong reply or bucket contents")
    last = calls[-1].owner
    payloads = [i for i in (last["key"], last["value"]) if i and last["grant"]]
    drops = payloads + ([last["grant"]] if last["grant"] else [])
    cleanup = dict(cleanup=drops, payload_cleanup=payloads)
    lines = [local_stream.compact(c.owner) for c in calls] + [local_stream.compact(cleanup)]
    base, groups, fields = local_stream.arena(output.stderr, lines, reuse, True)
    live = {}
    for c, events, cells in zip(calls, groups[:-1], fields, strict=True):
        o = c.owner
        grants = [(o["key"], len(c.key)), (o["value"], len(c.value or [])), (o["grant"], 48)]
        arena_capture.segment(live, events, grants, o["inside"]+o["caller"], base)
        arena_capture.check_fields(live, c.reply, o, cells)
    arena_capture.segment(live, groups[-1], [], drops, base)
    require(not live, "surviving allocation after table destruction")
    return base, groups, fields, lines


def locations(transfer, groups, stores):
    """Bind only the table and the local addresses that have no earlier source."""
    table = None
    locals_ = [{}, {}]
    for tag, row, _, fields in local_wire._records(transfer, 2 + int(stores)):
        if tag == b"B" and row == 1 and table is None and fields:
            table = local_wire._word(fields[0])
        if tag == b"L" and row <= 2 and len(fields) >= 2:
            site, addr = map(local_wire._word, fields[:2])
            if 1 <= site <= 7:
                locals_[row-1][site] = addr
    require(table and table % 8 == 0 and table+96 <= 2**64, "bad table address")
    for local, events in zip(locals_, groups[:2], strict=True):
        blocks = [(p, n) for kind, _, p, n in events if kind == "A"]
        for site, addr in [(0, table), *local.items()]:
            end = addr + (96 if site == 0 else 24 if site < 5 else 48)
            require(addr and addr % 8 == 0 and end <= 2**64 and
                    (site == 0 or end <= table or addr >= table+96) and
                    all(end <= p or p+n <= addr for p, n in blocks), "bad local address")
    return table, locals_


def record(*args):
    return " ".join(map(str, args)).encode("ascii")


def vector(ptr, n):
    return struct.pack("<QQQ", ptr, n, n).hex()


class Trace:
    """Generate the per-file records and the order of all primitive calls."""
    def __init__(self):
        self.ops = []
        self.row = self.tick = 0

    def writes(self, channel, steps):
        self.ops.extend((kind, ord(channel), data) for kind, data in steps)

    def route(self, channel, op):
        self.ops.append((ord(op), ord(channel), b""))

    def mark(self, tag, *args):
        self.route("T", "a")
        self.writes("T", recipe.transfer(record(tag, self.row, self.tick, *args)))
        self.route("T", "c")

    def guard(self, site, flag):
        self.mark("G", site, int(flag))

    def sample(self, site, addr, image):
        self.mark("L", site, addr, len(image)//2, image)

    def search(self, tag, *args, lookup=False):
        if lookup:
            self.mark("U", tag)
        self.writes("L" if lookup else "P", recipe.search(record(tag, self.row, self.tick, *args), lookup))

    def drop(self, addr, data, key):
        ptr, n = data
        image = vector(ptr, n)
        if key:
            self.sample(40, addr, image)
        self.sample(41, addr, image)
        self.mark("D", 41, n, 0, int(bool(n)))
        if n:
            self.mark("F", 1, ptr, n, 1)
            self.tick += 1

    def destroy(self, addr, key, value):
        self.sample(39, addr, vector(*key)+vector(*value))
        self.drop(addr, key, True)
        self.drop(addr+24, value, False)

    def call(self, c, table, local, events, fields, owner):
        self.row += 1
        empty = "00"*96
        insert = c.value is not None
        o = c.owner
        block = {i: (ptr, n) for kind, i, ptr, n in events if kind == "A"}
        key = block.get(o["key"], (0, 0))
        value = block.get(o["value"], (0, 0))
        bucket = block.get(o["grant"], (0, 0))[0]
        self.tick = int(bool(o["key"])) + int(bool(o["value"]))
        offset = 24*c.slot
        cell = table+offset
        left, right = vector(*key), vector(*value)
        pair = left+right
        require(set(local) == set(range(1, 8 if insert else 4)), "missing local sample")
        require(abs(local[1]-local[2]) >= 24, "overlapping caller arguments")
        if insert:
            require(abs(local[3]-local[4]) >= 24, "overlapping insertion arguments")
        reports = list(recipe.arena(owner))
        self.writes("A", reports[:2])
        mode = "w" if self.row == 1 else "a"
        self.route("L", mode)
        self.search("Q", local[1], *key, key[1], lookup=True)
        slot = 0
        for i, x in enumerate(c.key):
            slot = (3*slot + x) % 4
            self.search("H", i, key[0]+i, x, slot, lookup=True)
        self.search("B", cell, 0, 0, 0, lookup=True)
        self.search("E", slot, 0, 0, 0, 0, int(insert), int(insert), lookup=True)
        self.route("L", "c")

        self.mark("B", table, empty)
        self.sample(1, local[1], left)
        self.sample(2, local[2], right)
        self.guard(1, insert)
        self.route("P", mode)
        ptr = local[3] if insert else local[1]
        self.search("T", table, ptr)
        self.sample(3, ptr, left)
        if insert:
            self.sample(4, local[4], right)
        self.search("Q", ptr, *key, key[1])
        for i, x in enumerate(c.key):
            self.search("R", ptr, *key, key[1], i, i, x)
        self.search("S", cell, 0, 0, 0, ptr)
        self.search("E", 0, 0)
        self.route("P", "c")
        self.mark("S")
        self.guard(2 if insert else 3, False)
        header = empty
        if insert:
            for site in (5, 6, 7):
                self.sample(site, local[site], pair)
            if bucket:
                self.tick += 1
                self.mark("W", 0, cell+16, 1, 0)
            self.mark("W", 1, cell, bucket, int(bool(bucket)))
            self.sample(8, local[7], pair)
            self.guard(4, o["error"])
            if bucket:
                self.mark("D", 28, 0, 1, 0)
                self.mark("T", 1, local[7], 48, pair, bucket, pair)
                self.mark("W", 2, cell+8, 1, 0)
                header = empty[:2*offset]+vector(bucket, 1)+empty[2*offset+48:]
            else:
                self.destroy(local[7], key, value)
            self.guard(5, o["error"])
            self.guard(6, o["error"])
            self.guard(7, False)
            self.guard(8, not o["error"])
        self.guard(9, False)
        self.mark("E", table, header)
        self.writes("A", reports[2:4])
        self.guard(10, not insert)
        if not insert:
            self.drop(local[1], key, True)
        answer = list(recipe.reply(local_stream.compact(c.reply)))
        cut = 2 + int(insert)
        self.writes("R", answer[:cut])
        self.guard(11, False)
        self.writes("R", answer[cut:])
        self.writes("A", reports[4:])
        require(self.tick == len(events), "wrong clock at snapshot")
        self.events(events)
        for addr, image in fields:
            self.writes("A", recipe.arena(record("D", addr, image)))

        if bucket:
            # The row loop has advanced past count but row is still below
            # ROWS. These final local and limit observations are visible.
            self.row += 1
            self.tick = 0
            self.destroy(bucket, key, value)
            self.mark("F", 1, bucket, 48, 8)

    def events(self, events):
        for kind, owner, ptr, size in events:
            self.writes("A", recipe.arena(record(kind, owner, ptr, size)))

    def check(self, output):
        files = (output.stderr, output.search, output.stdout, output.transfer, output.lookup)
        for tag, data, name in zip(capture.FILES, files, ("owners", "search", "reply", "transfer", "lookup"),
                                   strict=True):
            expected = b"".join(bs for _, channel, bs in self.ops if channel == tag)
            require(data == expected, f"wrong {name} stream")
        capture.check(output.submissions, files, output.journal)
        actual = [(op, tag, bs) for op, _, tag, bs in capture.entries(output.submissions) if op != ord("o")]
        require(actual == self.ops, "wrong primitive or submission order")
        return len(actual)


def validate(calls, output, reuse, observed):
    base, groups, fields, lines = public(calls, output, reuse)
    counts = Counter()
    if observed:
        table, locals_ = locations(output.transfer, groups, bool(calls[-1].owner["grant"]))
        trace = Trace()
        if reuse:
            trace.writes("A", recipe.arena(record("B", base, local_stream.EXTENT)))
        for i, c in enumerate(calls):
            trace.call(c, table, locals_[i], groups[i], fields[i], lines[i])
        trace.writes("A", recipe.arena(lines[-1]))
        trace.events(groups[-1])
        counts["stdio"] = trace.check(output)
        counts["transfer"] = output.transfer.count(b"\n")
    # A bucket can take a retired payload address when the new payloads
    # occupy fewer slots. Only the first-fit allocator fixes the outcome.
    previous = {p for op, _, p, _ in groups[0] if op == "F"}
    granted = calls[-1].owner["grant"]
    if granted:
        bucket, = [p for op, owner, p, _ in groups[1] if op == "A" and owner == granted]
        counts["bucket_reuse"] = int(bucket in previous)
    outcome = "inserted" if granted else "refused" if calls[-1].owner["error"] else "missed"
    counts[outcome] = 1
    counts["descriptors"] = len(fields[-1])
    counts["cleanup"] = len(groups[-1])
    counts["second_grants"] = sum(kind == "A" for kind, *_ in groups[1])
    return counts


def exercise(directory, observed, reuse, controls):
    total = Counter()
    rejected = Counter()
    for i, (key, value) in enumerate(REFUSALS, 1):
        first = predict((1, key, value), 0)
        for j, command in enumerate(SECOND, 1):
            try:
                calls = first, predict(command, first.serial)
                output = run_pair(directory, calls, observed)
                total.update(validate(calls, output, reuse, observed))
                if controls and (key, value) == ([0], [0]) and command in (SUCCESS[3], REFUSED[-1], MISS[1]):
                    from local_c_second_controls import reject
                    rejected.update(reject(validate, calls, output, reuse))
            except (ValueError, OSError, subprocess.CalledProcessError) as exc:
                raise ValueError(f"two-row command pair {i}/{j}: {exc}") from exc
    expected = dict(second_grants=110, descriptors=80, cleanup=80, inserted=40, refused=20, missed=15,
                    bucket_reuse=16 if reuse else total["bucket_reuse"])
    if observed:
        expected.update(stdio=36530 + 75*int(reuse), transfer=5060)
    require(total == expected, "review second-call coverage")
    if controls:
        require(rejected == dict(transfer=110, stderr=29, search=15, lookup=12, submissions=12, stdout=3,
                                 journal=3), "review second-call controls")
    return total, rejected


def run(history, sources, controls):
    require((history / "process.c").read_bytes() == (sources / "plain/process.c").read_bytes(),
            "wrong C input for this history")
    for sanitize in (False, True):
        mode = "ASan/UBSan" if sanitize else "ordinary"
        for reuse in (False, True):
            allocator = "Reuse" if reuse else "System"
            for label in ("plain", "observed"):
                observed = label == "observed"
                with TemporaryDirectory(prefix="second-call-") as tmp:
                    source = sources / label
                    directory = shutil.copytree(source, Path(tmp) / label)
                    arena_capture.build(directory, sanitize, reuse, fields=True)
                    try:
                        counts, rejected = exercise(directory, observed, reuse, controls and observed)
                    except ValueError as exc:
                        raise ValueError(f"{mode} {allocator} {label}: {exc}") from exc
                    require(checked_files(directory) == checked_files(source), "altered C source")
                    print(mode, allocator, label, len(REFUSALS)*len(SECOND), "pairs",
                          dict(sorted(counts.items())), flush=True)
                    if rejected:
                        print(mode, allocator, sum(rejected.values()), "edits rejected",
                              dict(sorted(rejected.items())), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", required=True, type=Path)
    parser.add_argument("--sources", type=Path, help="archived directory containing plain and observed C")
    parser.add_argument("--controls", action="store_true", help="reject altered second-call observations")
    args = parser.parse_args()
    if args.sources is None:
        from local_c_direct import stage_c
        with TemporaryDirectory(prefix="second-call-c-") as tmp:
            stage_c(Path(tmp), args.history)
            run(args.history, Path(tmp), args.controls)
    else:
        run(args.history, args.sources, args.controls)
