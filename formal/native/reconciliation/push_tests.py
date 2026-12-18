#!/usr/bin/env python3
"""Exercise the push observations independently of the archive manifest.

Only read retained files as data. Check the unmodified evidence before
changing each independent comparison, interpreter input and visit count.
"""
import argparse
from copy import deepcopy
from io import BytesIO
import json
from pathlib import Path
import struct

if __package__:
    from . import push_image, push_probe, refill_probe
else:
    import push_image
    import push_probe
    import refill_probe

require = push_probe.require


def _reject(check, reason):
    try:
        check()
    except ValueError as error:
        require(str(error) == reason, f"unexpected failure for {reason}: {error}")
        return 1
    raise ValueError("accepted a change expecting " + reason)


def _flip(value):
    """Change one bit, keeping integer values and digest spellings well typed."""
    if isinstance(value, str):
        return f"{int(value[0], 16) ^ 1:x}" + value[1:]
    return value ^ 1


def _comparisons(report, prior):
    push_probe.compare(report, prior)
    count = 0
    fields = ("seed", "rows", "receipts_sha256", "states_sha256", "final_state", "draws",
              "decisions", "sums", "chunks", "live_bytes", "column_sha256")
    for case in range(1 + len(prior["edge_cases"])):
        for key in fields:
            altered = deepcopy(prior)
            part = altered if case == 0 else altered["edge_cases"][case - 1]
            value = part[key]
            if key == "chunks":
                value[-1][2] = _flip(value[-1][2])
            elif isinstance(value, dict):
                field = next(iter(value))
                value[field] = _flip(value[field])
            elif isinstance(value, list):
                value[-1] = _flip(value[-1])
            else:
                part[key] = _flip(value)
            count += _reject(lambda: push_probe.compare(report, altered), "different generator " + key)
    return count


def _inputs(machine, report):
    count = 0
    for key in ("start", "words", "setup", "body", "table"):
        altered = deepcopy(machine)
        if key == "start":
            altered[key] ^= 4
            reason = "invalid push input"
        else:
            altered[key][0] ^= 1
            reason = "changed push input" if key == "words" else "changed generator input"
        count += _reject(lambda: push_probe.check(altered, report), reason)
    return count


def _visits(paths, synthetic):
    # Each ladder mode runs 32 successful cases. Every mode and column
    # pair reaches its growth BL twice, at lengths zero and three.
    for key, repetitions in (("success_visits", 32), ("full_visits", 2)):
        require(synthetic[key] == [n * repetitions for n in paths[key]],
                "synthetic visits differ from encoded paths " + key)
    raw = struct.pack("<286Q", *synthetic["success_visits"], *synthetic["full_visits"])
    require(push_probe._synthetic(BytesIO(raw)) == synthetic, "changed synthetic push summary")
    count = 0
    for pos in range(0, len(raw), 8):
        altered = bytearray(raw)
        altered[pos] ^= 1
        count += _reject(lambda: push_probe._synthetic(BytesIO(altered)), "unexpected push control flow")
    return count


def exercise(root):
    image = root / "refill/boundary/observed/project"
    machine = push_probe.read(image)
    decoded = push_image.check(image)
    require(all(machine[k] == decoded[k] for k in ("start", "words")), "different push program")
    raw = (root / "push.json").read_bytes()
    report = push_probe.check(machine, json.loads(raw))
    require(raw == push_probe._encode(report), "noncanonical push report")
    raw = (root / "refill/replay.json").read_bytes()
    prior = refill_probe.check(machine, json.loads(raw))
    require(raw == refill_probe._encode(prior), "noncanonical generator report")
    counts = {"comparisons": _comparisons(report, prior), "inputs": _inputs(machine, report),
              "visits": _visits(decoded["paths"], report["synthetic"])}
    require(counts == {"comparisons": 55, "inputs": 5, "visits": 286}, "incomplete push controls")
    return counts


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, required=True)
    args = p.parse_args()
    print(json.dumps(exercise(args.archive), sort_keys=True))
