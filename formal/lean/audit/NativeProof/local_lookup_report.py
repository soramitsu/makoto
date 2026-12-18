"""Rebuild address-free lookup and condition indexes and compare with fresh C runs."""
import argparse
import csv
from pathlib import Path

import arena_capture
import local_branch_controls
import local_guard_capture
import local_report
from local_report import line, join
from retry_c import require


def by_call(text):
    groups = [[] for _ in range(35)]
    for row in csv.DictReader(text.splitlines(), delimiter="\t"):
        groups[int(row["call"])-1].append(row)
    return groups


def render(work):
    inputs, owners = arena_capture.inputs(work)
    samples = by_call(local_report.render(work)["local-steps.tsv"])
    guards = by_call(local_branch_controls.render(work))
    lookups = [line("call", "query", "hash_slots", "bucket", "length", "capacity", "stop", "hit",
                    "grows", "target", "request_bytes")]
    candidates = [line("call", "index", "stored", "result", "memcmp_width")]
    conditions = [line("call", "marker", "site", "left", "right", "taken", "drop_tick", "owner")]
    payload = {0: 0}
    buckets, caps = [[] for _ in range(4)], [0]*4
    expected = {"lookup": [], "limits": [], "limit_order": []}
    calls = zip(inputs, owners["calls"], guards, samples, strict=True)
    for n, (row, call, decisions, locals_) in enumerate(calls, 1):
        for field in ("key", "value"):
            if call[field]:
                require(call[field] not in payload, "reused owner")
                payload[call[field]] = len(row[field])
        key, insert = row["key"], row["op"] == "insert"
        steps, probes, slot = [], [], 0
        for byte in key:
            slot = (slot*3+byte) % 4
            steps.append((byte, slot))
        chain, cap = buckets[slot], caps[slot]
        size = j = len(chain)
        for i, (stored, _) in enumerate(chain):
            code = 0 if not key or len(key) != len(stored) else 1+int(key == stored)
            probes.append((i, stored, code))
            outcome = ("empty" if key == stored else "length", "different", "equal")[code]
            candidates.append(line(n, i, "0x"+bytes(stored).hex(), outcome, len(key) if code else 0))
            if key == stored:
                j = i
                break
        hit = j < size
        grows = insert and not hit and size == cap
        target = max(1, 2*cap) if grows else cap
        request = 48*target if grows else 0
        require(request == call["request"], "unexpected reservation size")
        lookups.append(line(n, "0x"+bytes(key).hex(), join(h for _, h in steps) or "-", slot,
                            size, cap, j, int(hit), int(grows), target, request))
        expected["lookup"].append((steps, probes, slot, size, cap, j, int(hit), int(grows), target))

        probes, order, k = [], [], 0

        def limit(site, a, b, bit, tick="-", owner="-"):
            probes.append((site, a, b, bit) if site != 41 else (site, tick, a, bit))
            order.append((site, bit))
            conditions.append(line(n, len(order), site, a, b, bit, tick, owner))

        def advance(until):
            nonlocal k
            require(k <= until <= len(locals_), "invalid observation position")
            for sample in locals_[k:until]:
                site = int(sample["site"])
                order.append((0, site))
                if site == 41:
                    owner = int(sample["payload_ids"])
                    width = payload[owner]
                    limit(41, width, 0, int(width > 0), int(sample["tick"]), owner)
            k = until

        for g in decisions:
            advance(int(g["samples_before"]))
            event = int(g["site"]), int(g["taken"])
            order.append(event)
            if event == (4, 0):
                limit(28, size, target, int(size >= target))
            elif event == (2, 1):
                limit(31, j, size, int(j < size))
            elif event == (3, 1):
                limit(32, j, size, int(j >= size))
        advance(len(locals_))
        expected["limits"].append(probes)
        expected["limit_order"].append(order)

        refused = grows and row["fail_at"] == 1
        if hit:
            if insert:
                chain[j] = [key, row["value"]]
            else:
                del chain[j]
        elif insert and not refused:
            chain.append([key, row["value"]])
            caps[slot] = target
        require(call["error"] == refused and row["buckets"] == buckets and row["capacity"] == caps,
                f"wrong post-state at call {n}")
    require((len(lookups), len(candidates), len(conditions)) == (36, 57, 93), "incomplete index")
    return {"lookups.tsv": "".join(lookups), "candidates.tsv": "".join(candidates),
            "conditions.tsv": "".join(conditions)}, expected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", type=Path, required=True)
    parser.add_argument("--observe", action="store_true")
    destination = parser.add_mutually_exclusive_group()
    destination.add_argument("--write", type=Path, help="write indexes to a new directory")
    destination.add_argument("--check", type=Path, help="compare indexes with an existing directory")
    args = parser.parse_args()
    tables, expected = render(args.history)
    if args.write:
        args.write.mkdir()
    for name, text in tables.items():
        if args.write:
            (args.write/name).write_bytes(text.encode("ascii"))
        if args.check:
            require((args.check/name).read_bytes() == text.encode("ascii"), f"changed {name}")
    print("Reconstructed 35 lookups, 56 candidates and 92 tests in 902 markers.")
    if args.observe:
        for sanitize in (False, True):
            records = local_guard_capture.capture(args.history, sanitize)
            for layout in ("System", "Reuse", "Fresh"):
                for field, data in expected.items():
                    require(records[layout][field] == data, f"{layout} {field} mismatch")
            print("Matched all three live layouts.", flush=True)
