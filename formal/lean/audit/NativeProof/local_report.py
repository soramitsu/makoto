"""Reconstruct the local steps and the source of each returned value without exporting pointers."""
import argparse
from collections import Counter
import json
from pathlib import Path

import arena_capture
import header_capture
import local_assign
import local_capture
from retry_c import require
from transfer_capture import APPEND, REPLACE, REMOVE, SAVE, operations


def join(values):
    return ",".join(map(str, values))


def line(*cells):
    return "\t".join(map(str, cells)) + "\n"


def copies(n, instructions, plan, record):
    """Resolve each projected operand using only earlier outputs in this call."""
    raw = record["locals"][n-1] if record is not None else None
    seen = {}
    for step, (op, sample) in enumerate(zip(instructions, plan, strict=True), 1):
        site, operands = op
        require(site == sample[0], "unexpected copy site")
        fields = []
        for j, (owner, (source, field)) in enumerate(zip(sample[3], operands, strict=True)):
            if source:
                require(source in seen and 0 <= field < len(seen[source]), "missing copy source")
                origin, expected, bits, path = seen[source][field]
                parent = path[-1]
            else:
                require(field == j, "invalid root index")
                origin = {(1, 0): "key", (2, 0): "value", (11, 0): "prior", (25, 0): "removed",
                          (25, 1): "prior", (31, 0): "zero"}[site, j]
                parent, expected, bits, path = "-", owner or 0, 0, ()
                if raw is not None and site in (1, 2):
                    bits = raw[site-1][4][0]
                elif raw is not None and site in (11, 25):
                    bits = record["transfers"][n-1][0][-1][j]
            require((owner or 0) == expected, "copy changes payload identity")
            if raw is not None:
                require(raw[step-1][4][j] == bits, "copy changes descriptor bits")
            path += (step,)
            fields.append((origin, expected, bits, path))
            yield line(n, step, site, j, expected, parent, source or "-", field if source else "-",
                       origin, len(path)-1, join(path))
        seen[site] = fields


def trace(rows, calls, groups, cleanup, paths, observed=None):
    steps = [line("call", "step", "site", "function", "object", "tick", "markers_before",
                  "payload_ids", "same_object_step", "field_offset")]
    origins = [line("call", "operation", "key_hex", "value_hex", "owner", "source_call", "source_kind",
                    "source_offset", "write_calls", "bucket_owners", "value_offsets", "save_site",
                    "return_step", "drop_step")]
    edges = [line("call", "step", "site", "field", "owner", "source_step", "source_site",
                  "source_field", "root", "copies", "steps_from_root")]
    memory, live, grants, releases, sources = {}, {}, {}, {}, {}
    prior = {"buckets": [[] for _ in range(4)], "storage": [0]*4}
    contents = prior["buckets"]
    sites, descriptors, empty = Counter(), 0, 0
    for n, (row, call, events) in enumerate(zip(rows, calls, groups, strict=True), 1):
        slot = 0
        for b in row["key"]:
            slot = (slot*3+b) % 4
        hit = next((j for j, (key, _) in enumerate(contents[slot]) if key == row["key"]), None)
        plan = list(local_capture.route(row, call, prior["buckets"], hit, slot))
        if row["op"] == "remove":
            branch = 0 if hit is None else 4
        elif hit is not None:
            branch = 3
        else:
            branch = 1 if call["error"] else 2
        edges.extend(copies(n, paths[branch], plan, observed))
        last = {}
        for step, (site, tick, ordinal, ids, earlier, offset) in enumerate(plan, 1):
            fn, obj = next((fn, obj) for fn, _, _, s, obj, _ in local_capture.SITES
                           if s == site and (s != 3 or (fn == "mk_fn22") == (row["op"] == "insert")))
            steps.append(line(n, step, site, fn, obj, tick, ordinal, join(i or 0 for i in ids),
                              last[earlier] if earlier else "-", offset if earlier else "-"))
            last[site] = step
            sites[site] += 1
            descriptors += len(ids)

        ops = list(operations(row, call, hit, slot, prior))
        if observed is not None:
            require(observed["results"][n-1] == hit, "changed search result")
            samples = observed["locals"][n-1]
            require([s[:3] for s in samples] == [list(p[:3]) for p in plan], "changed local step")
            actual = observed["transfers"][n-1]
            require(len(ops) == len(actual), "changed transfer count")
        saved = None
        for tick in range(len(events)+1):
            # Take the entire input first, even when two ranges overlap.
            while ops and ops[0][1] == tick:
                op, _, src, off, dst, at, ids = ops.pop(0)
                size = 24*len(ids)
                p = live[src]+off if src else None
                q = live[dst]+at if dst else None
                if observed is not None:
                    kind, t, left, right, width, _, _ = actual[len(actual)-len(ops)-1]
                    require((kind, t, width) == (op, tick, size) and
                            (not src or p == left) and (not dst or q == right), "changed copy location")
                if src:
                    values = [memory[p+j] for j in range(size)]
                    require([a[2] for a in values] == [v for v in ids for _ in range(24)], "mixed owners")
                else:
                    require(op in (APPEND, REPLACE) and n not in sources, "unexpected assignment")
                    sources[n] = op
                    values = [(n, j, ids[j//24], ()) for j in range(size)]
                if dst:
                    for j, (start, byte, owner, path) in enumerate(values):
                        cell = (n, dst, at+24*(j//24))
                        memory[q+j] = start, byte, owner, path+(cell,)
                else:
                    require(op in (REMOVE, SAVE) and saved is None, "unexpected saved descriptor")
                    saved = values[24:] if op == REMOVE else values
                    require(saved[0][3][-1][1:] == (src, off + (24 if op == REMOVE else 0)),
                            "save reads the wrong cell")
            if tick < len(events):
                action, serial, base, length = events[tick]
                if action == "A":
                    live[serial], grants[serial] = base, n
                else:
                    require(live.pop(serial) == base, "incorrect release")
                    releases[serial] = n
                    for j in range(length):
                        memory.pop(base+j, None)
        require(not ops and (saved is not None) == (24 in last) == (call["previous"] is not None),
                "missing or unexpected result")
        if saved:
            start, first, owner, path = saved[0]
            op = sources.pop(start)
            require(start < n and owner == call["previous"] and first == (24 if op == APPEND else 0)
                    and saved == [(start, first+j, owner, path) for j in range(24)], "mixed value sources")
            require(rows[start-1]["value"] == row["previous"] and rows[start-1]["key"] == row["key"],
                    "wrong original argument")
            require(all(next_row["key"] != row["key"] or next_row["reply"] == "error"
                        for next_row in rows[start:n-1]), "intervening update to the same key")
            if owner:
                require((grants[owner], releases[owner]) == (start, n) and call["caller"][-1] == owner,
                        "wrong allocation lifetime")
            else:
                empty += 1
            if observed is not None:
                original = local_capture.at(observed["locals"][start-1], 2)
                require(original[4] == samples[last[24]-1][4] == samples[last[41]-1][4],
                        "changed delivered argument")
            origins.append(line(n, row["op"], "0x"+bytes(row["key"]).hex(), "0x"+bytes(row["previous"]).hex(),
                                owner, start, "append" if op == APPEND else "replace", first,
                                *(join(group) for group in zip(*path)), 11 if row["op"] == "insert" else 25,
                                last[24], last[41]))
        prior, contents = call, row["buckets"]
    for action, serial, base, size in cleanup:
        require(action == "F" and live.pop(serial) == base, "wrong cleanup")
        for j in range(size):
            memory.pop(base+j, None)
    require(not live and not memory and not sources, "unaccounted storage or assignment")
    require(set(sites) == set(range(1, 42)) and len(steps) == 549 and descriptors == 693
            and sites[41] == 66 and len(origins) == 17 and empty == 6, "wrong local coverage")
    require(len(edges) == 694, "incomplete assignment projection")
    return {"local-steps.tsv": "".join(steps), "value-origins.tsv": "".join(origins),
            "local-copies.tsv": "".join(edges)}


def render(work, observe=False):
    rows, owners = arena_capture.inputs(work)
    data = json.loads((work/"arena.json").read_bytes())
    arena_capture.validate(work, data)
    paths = local_assign.project(work)
    result = trace(rows, owners["calls"], data["calls"], data["cleanup"][-1], paths)

    def fresh(group):
        return [(tag, serial, serial*arena_capture.STRIDE, size) for tag, serial, _, size in group]

    require(result == trace(rows, owners["calls"], list(map(fresh, data["calls"])),
                            fresh(data["cleanup"][-1]), paths),
            "normalized layouts disagree")
    if observe:
        for sanitize in (False, True):
            records = header_capture.capture(work, sanitize)
            require(set(records) == {"System", "Reuse", "Fresh"}, "missing layout")
            for record in records.values():
                require(result == trace(rows, owners["calls"], record["calls"], record["cleanup"][-1], paths, record),
                        "live observations disagree")
            print("Matched all local steps, copy sources and value origins in three live layouts.")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", required=True, type=Path)
    parser.add_argument("--observe", action="store_true", help="compare ordinary and sanitized C")
    dest = parser.add_mutually_exclusive_group()
    dest.add_argument("--write", type=Path, help="write all three TSV files into a new directory")
    dest.add_argument("--check", type=Path, help="compare all three TSV files with an existing directory")
    args = parser.parse_args()
    result = render(args.history, args.observe)
    if args.write:
        args.write.mkdir()
    for name, text in result.items():
        if args.write:
            (args.write/name).write_bytes(text.encode())
        if args.check:
            require((args.check/name).read_bytes() == text.encode(), f"changed {name}")
    print("Reconstructed 548 observations, 693 descriptors and 16 returned values, including 6 empty vectors.")
    print("Followed 587 C copies from 106 roots across all five paths.")
    print("All 384 returned descriptor bytes trace to their original arguments in both normalized layouts.")
