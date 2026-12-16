#!/usr/bin/env python3
"""Independently decode the Columns lifetime probe's event transcript.

The retained report contains digests. Regenerate candidate input and
output bytes with trusted local code, bind them to those digests, then
derive the required release order, layouts and ledger from first principles.
Mutation checks bypass the digests and final canonical report comparison.
No archived executable or observer is run.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

if __package__:
    from . import lifetime_probe as probe
else:
    import lifetime_probe as probe

require = probe.require
PROFILES = ("empty", "full", "mixed", "cleared", "refilled")
WIDTHS = (1, 8, 8, 8, 8, 8, 8, 1)
RUN = "bridge/push/refill/boundary/projection/seeded/capture/stack/caller/arm/validation/delta-run"


def _ranges():
    # List the requested cases independently of the observer's iterator.
    for n, width, stops in (
        (1, 1, (0,)),
        (3, 7, (1,)),
        (23, 7, (0, 6, 7, 8, 21, 22)),
        (10**6, 2**16 - 1, (65534, 65535, 65536, 999999)),
    ):
        for fault in (*stops, None):
            yield n, width, fault


def _batch(case, row):
    n, width, fault = case
    require((row["rows"], row["width"], row["defect"]) == case, "batch input")
    # The producer fills a complete chunk before the consumer inspects
    # the first row. The refused row is staged but never added to totals.
    calls = accepted = code = maintenance = payments = 0
    for start in range(0, n, width):
        calls += 1
        stop = min(start + width, n)
        if fault is not None and fault < stop:
            accepted, code = fault, 1
        else:
            accepted = stop
        maintenance += len(range(start + start % 2, accepted, 2))
        payments += len(range(start + 1 - start % 2, accepted, 2))
        if code:
            break
    cap, live = min(n, width), stop - start
    sums = [maintenance, 5*maintenance, 2*maintenance, 3*maintenance,
            payments, 11*payments, 7*payments]
    for key, value in (("capacity", cap), ("final_length", live), ("calls", calls),
                       ("reads", stop), ("accepted", accepted), ("code", code), ("sums", sums)):
        require(row[key] == value, "batch " + key)
    return [cap]*8, [live]*8, [calls, stop, accepted, code, *sums]


def _fields(events, mask, caps, lengths):
    require(len(events) == mask.bit_count(), "release count")
    # Consume the least remaining bit. A second release of a column
    # cannot replace an omitted one, even with an identical layout.
    for lane, cap, live, size, align in events:
        first = mask & -mask
        require(lane == first.bit_length() - 1, "release order")
        mask -= first
        require(cap == caps[lane], "capacity")
        require(live == lengths[lane], "live length")
        require(size == cap * WIDTHS[lane], "size")
        require(align == WIDTHS[lane], "alignment")


def _reject(why, check, *args):
    try:
        check(*args)
    except ValueError as err:
        require(str(err) == why, "unexpected rejection for " + why)
        return 1
    raise ValueError("accepted changed " + why)


def _event_edits(events, *shape):
    # Insert one extra release, including in every no-storage case.
    edits = _reject("release count", _fields, events + [[0, 1, 0, 1, 1]], *shape)
    for i in range(len(events)):
        edits += _reject("release count", _fields, events[:i] + events[i+1:], *shape)
        if i:
            swapped = events.copy()
            swapped[i], swapped[i-1] = swapped[i-1], swapped[i]
            edits += _reject("release order", _fields, swapped, *shape)
        for j, why in enumerate(("release order", "capacity", "live length", "size", "alignment")):
            trial = events.copy()
            trial[i] = events[i].copy()
            trial[i][j] ^= 1
            edits += _reject(why, _fields, trial, *shape)
    return edits


def _batch_edits(case, row):
    edits = 0
    for key in ("capacity", "final_length", "calls", "reads", "accepted", "code"):
        edits += _reject("batch " + key, _batch, case, {**row, key: row[key] ^ 1})
    for i in range(7):
        sums = row["sums"].copy()
        sums[i] ^= 1
        edits += _reject("batch sums", _batch, case, {**row, "sums": sums})
    return edits


def _summary(records):
    by_lane = Counter()
    released = live_bytes = empty = swaps = 0
    for events in records:
        swaps += len(events[1:])
        for lane, _, live, size, align in events:
            by_lane[lane] += 1
            released += size
            live_bytes += live * align
            empty += live == 0
    count = by_lane.total()
    changes = dict.fromkeys(("pointer", "size", "alignment", "omission"), count)
    changes.update(swap=swaps, extra=len(records))
    return {"drops": len(records), "releases": count, "released_bytes": released,
            "live_bytes": live_bytes, "zero_length_releases": empty,
            "releases_by_lane": [by_lane[i] for i in range(8)], "observer_changes": changes,
            "rejected_changes": sum(changes.values())}


def _audit(data, stdin, stdout):
    require(sha256(stdin).hexdigest() == data["stdin_sha256"], "input digest")
    require(sha256(stdout).hexdigest() == data["stdout_sha256"], "transcript digest")
    require(tuple(data["column_bytes"]) == WIDTHS, "column widths")
    require(set(data["profiles"]) == set(PROFILES), "subset profiles")
    cases = list(_ranges())
    require(len(cases) == len(data["batches"]), "batch count")
    inputs = stdin.splitlines()
    outputs = stdout.splitlines(keepends=True)
    require(len(inputs) == len(outputs) == len(PROFILES)*256 + len(cases), "case count")
    records = []
    calls = event_edits = batch_edits = 0
    for i, (args, line) in enumerate(zip(inputs, outputs, strict=True)):
        mode, slot = divmod(i, 256)
        if mode < len(PROFILES):
            mask = slot
            name = PROFILES[mode]
            request = [mode, mask]
            caps = [7]*8 if name in ("empty", "full") else list(range(9, 17))
            live = {"full": caps, "mixed": list(range(8)),
                    "refilled": list(range(1, 9))}.get(name, [0]*8)
            suffix = []
        else:
            case = cases[slot]
            n, width, defect = case
            request = [5, n, width, n if defect is None else defect]
            row = data["batches"][slot]
            caps, live, suffix = _batch(case, row)
            batch_edits += _batch_edits(case, row)
            calls += suffix[0]
            mask = 255
        require(list(map(int, args.split())) == request, "request order")
        index, edits, count, *tail = map(int, line.split())
        require(index == i and count == mask.bit_count(), "case header")
        require(edits == max(1, 5*count), "observer controls")
        require(len(tail) == 5*count + len(suffix) and tail[5*count:] == suffix, "batch output")
        events = [tail[j:j+5] for j in range(0, count*5, 5)]
        _fields(events, mask, caps, live)
        event_edits += _event_edits(events, mask, caps, live)
        records.append(events)

    for i, name in enumerate(PROFILES):
        group = slice(256*i, 256*(i+1))
        digest = sha256(b"".join(outputs[group])).hexdigest()
        expected = {**_summary(records[group]), "stdout_sha256": digest}
        require(expected == data["profiles"][name], "profile totals " + name)
    totals = _summary(records)
    require(totals == data["all_drops"], "release totals")
    return {"drops": len(records), "releases": totals["releases"], "calls": calls,
            "event_edits": event_edits, "batch_edits": batch_edits}


def check(root):
    raw = (root / "lifetime.json").read_bytes()
    predicted, _, stdin, stdout = probe._prepare(root / RUN)
    counts = _audit(json.loads(raw), stdin, stdout)
    probe._compare(predicted, raw)
    return counts


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, required=True)
    args = p.parse_args()
    print(json.dumps(check(args.archive), sort_keys=True))
