"""Run two System calls in one process after a refused first insertion."""
import argparse
from collections import Counter
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory, TemporaryFile
from typing import NamedTuple

import arena_capture
from local_c_direct_live import REFUSALS, checked_files, refusal_rows
import local_stream
import local_wire
from retry_c import require


# (refused_at, key, value). None removes a key. An empty list inserts
# an empty vector. The second queries select all four bucket positions.
# The long removal repeats the very key just refused in the last group.
SECOND = ((0, [], None), (2, REFUSALS[-1][0], None),
          (1, [1], []), (1, [], [255]), (1, [0, 255], [0, 1]))


def lookup(raw, commands, groups):
    """Check the clock after input allocation and the empty miss in each row."""
    records = local_wire._records(raw, 2)
    base = None
    for row, ((_, key, value), events) in enumerate(zip(commands, groups, strict=True), 1):
        def read(tag):
            entry = next(records, None)
            require(entry and entry[:3] == (tag, row, len(events)//2)
                    and local_wire._lookup(tag, entry[3]), "wrong lookup site or event clock")
            return list(map(int, entry[3]))

        ptr = events[0][2] if key else 0
        require(read(b"Q")[1:] == [ptr, len(key), len(key)], "wrong query")
        slot = 0
        for i, byte in enumerate(key):
            slot = (3*slot + byte) % 4
            require(read(b"H") == [i, ptr+i, byte, slot], "wrong hash step")
        bucket = read(b"B")
        if base is None:
            base = bucket[0] - 24*slot
        require(base > 0 and bucket == [base + 24*slot, 0, 0, 0], "wrong bucket after refusal")
        grows = int(value is not None)
        require(read(b"E") == [slot, 0, 0, 0, 0, grows, grows], "wrong miss or growth")
    require(next(records, None) is None, "extra lookup after second row")


class Plan(NamedTuple):
    commands: tuple
    data: bytes
    stdout: bytes
    owners: list
    allocations: list


def plan(first, second):
    """Compute the commands and expected observations independently of placement."""
    commands = ((1, *first), second)
    lines, replies, owners, allocations = ["2"], [], [], []
    serial = 0
    for refused, key, value in commands:
        words = [int(value is not None), refused]
        grants = []
        for payload in (key, value):
            if payload is not None:
                words.extend([len(payload), *payload])
                serial += int(bool(payload))
                grants.append((serial if payload else 0, len(payload)))
        lines.append(" ".join(map(str, words)))
        allocations.append(grants)
        if value is not None:
            reply, owner, _ = refusal_rows(grants)
        else:
            # A missed removal borrows the query and drops it after leaving the call.
            buckets, zeros = [[], [], [], []], [0, 0, 0, 0]
            reply = local_stream.compact(dict(attempts=0, requests=[], reply="ok", previous=None,
                                              buckets=buckets, capacity=zeros))
            query = grants[0][0]
            owner = local_stream.compact(dict(key=query, value=None, request=0, grant=0, error=False,
                                              previous=None, inside=[], caller=[query] if query else [],
                                              retired=[], buckets=buckets, storage=zeros))
        replies.append(reply)
        owners.append(owner)

    data = ("\n".join(lines)+"\n").encode("ascii")
    cleanup = local_stream.compact(dict(cleanup=[], payload_cleanup=[]))
    return Plan(commands, data, b"\n".join(replies)+b"\n", [*owners, cleanup], allocations)


def capture(directory, observed, data):
    with TemporaryDirectory(dir=directory) as tmp, TemporaryFile(dir=tmp) as out, TemporaryFile(dir=tmp) as err:
        subprocess.run([directory / "observe"], cwd=tmp, input=data, stdout=out, stderr=err, check=True)
        out.seek(0)
        err.seek(0)
        queries = (Path(tmp) / "lookup.log").read_bytes() if observed else None
        return out.read(), err.read(), queries


def check(expected, stdout, stderr, queries, *, reuse):
    require(stdout == expected.stdout, "wrong pair of replies")
    base, groups, fields = local_stream.arena(stderr, expected.owners, reuse, True)
    final = groups.pop()
    require(fields == [[], []] and not final, "unexpected fields or cleanup events")
    live = {}
    for events, grants in zip(groups, expected.allocations, strict=True):
        drops = [owner for owner, _ in grants if owner]
        arena_capture.segment(live, events, grants, drops, base)
        # Only simultaneous allocations must be disjoint. A freed address may recur.
        require(not live, "live payload at row boundary")
    if queries is not None:
        lookup(queries, expected.commands, groups)
    return base, groups


def reuse_counts(groups, *, first_fit):
    """Compare released and allocated addresses, without logging process addresses."""
    old = {p: (owner, n) for op, owner, p, n in groups[0] if op == "F"}
    new = {p: (owner, n) for op, owner, p, n in groups[1] if op == "A"}
    shared = old.keys() & new.keys()
    if first_fit:
        require(len(shared) == min(len(old), len(new)), "missing first-fit reuse")
    counts = Counter(reusing=int(bool(shared)), allocations=len(old)+len(new))
    for p in shared:
        before, after = old[p], new[p]
        require(before[0] < after[0], "stale ID at reused address")
        counts["equal" if before[1] == after[1] else "larger" if before[1] < after[1] else "smaller"] += 1
    return counts


def pair(directory, observed, first, second):
    expected = plan(first, second)
    _, groups = check(expected, *capture(directory, observed, expected.data), reuse=False)
    return reuse_counts(groups, first_fit=False)


def run(history, sources):
    require((history / "process.c").read_bytes() == (sources / "plain/process.c").read_bytes(),
            "wrong C input for this history")
    for sanitize in (False, True):
        for label in ("plain", "observed"):
            with TemporaryDirectory(prefix="two-rows-") as tmp:
                source = sources / label
                directory = shutil.copytree(source, Path(tmp) / label)
                arena_capture.build(directory, sanitize, False, fields=True)
                mode = "ASan/UBSan" if sanitize else "ordinary"
                counts = Counter()
                for i, first in enumerate(REFUSALS, 1):
                    for j, second in enumerate(SECOND, 1):
                        try:
                            counts.update(pair(directory, label == "observed", first, second))
                        except (ValueError, OSError, subprocess.CalledProcessError) as exc:
                            raise ValueError(f"{mode} {label} pair {i}/{j}: {exc}") from exc
                require(checked_files(directory) == checked_files(source), "altered C source")
                print(mode, label, len(REFUSALS)*len(SECOND), "two-row runs checked",
                      dict(sorted(counts.items())), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", required=True, type=Path)
    parser.add_argument("--sources", type=Path, help="archived directory containing plain and observed C")
    args = parser.parse_args()
    if args.sources is None:
        from local_c_direct import stage_c
        with TemporaryDirectory(prefix="row-c-") as tmp:
            stage_c(Path(tmp), args.history)
            run(args.history, Path(tmp))
    else:
        run(args.history, args.sources)
