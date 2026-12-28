#!/usr/bin/env python3
"""Reconstruct the compiled bridge transcript independently from case records.

The native observer compares stdout byte for byte. These checks derive
each line from the accepted prefix, including carry across 64-bit limbs,
then compare the digest and the canonical report. No retained code runs.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

if __package__:
    from . import lifetime_archive as audit, bridge_probe as probe
else:
    import lifetime_archive as audit
    import bridge_probe as probe

require = probe.require
MASK = (1 << 64) - 1


def _change(start, count):
    end = start + count
    maintenance = len(range(start + (start % 2), end, 2))
    payment = count - maintenance
    return [maintenance, 5*maintenance, 2*maintenance, 3*maintenance,
            payment, 11*payment, 7*payment]


def _words(amounts):
    raw = bytearray()
    for value, width in zip(amounts, (8, 16, 16, 16, 8, 16, 16), strict=True):
        raw.extend(value.to_bytes(width, "big"))
    return [int.from_bytes(raw[i:i+8], "big") for i in range(0, 96, 8)]


def _output(row, i):
    n, lo, hi, fault = (row[k] for k in ("len", "lo", "hi", "fault"))
    code, count = row["code"], row["accepted"]
    require(code == min(fault, 7), "changed refusal code")
    if code == 7:
        require(lo > hi or hi > n or hi-lo > 65535 or 8 <= fault < 16, "valid rejection")
        require(count == 0, "rejection consumed rows")
    elif code == 0:
        require(0 <= lo <= hi <= n and count == hi-lo <= 65535, "wrong accepted range")
    else:
        require(0 <= lo <= lo + count == row["position"] < hi <= n, "wrong refusal position")
    extra = row["extra"]
    # Each extra element across the eight lanes takes 50 bytes.
    # Unequal spare capacity adds 8*(1+2+...+6) + 7 more bytes.
    reserved = 50*(n + extra) + (175 if extra else 0)
    live = 50*n - (1 if fault in (8, 15) else 8 if fault >= 8 else 0)
    require(reserved == row["reserved_bytes"] and reserved-live == row["tail_bytes"],
            "changed storage extent")
    change = _change(lo, count)
    opening = [1, MASK, 2*MASK, 3*MASK, 4, 5*MASK, 6*MASK]
    field = row["overflow_field"]
    if code in (4, 5):
        require(field is not None and (field in (0, 4)) == (code == 4), "wrong overflow field")
        maximum = MASK if code == 4 else (1 << 128)-1
        opening[field] = maximum-change[field]
        require(_change(lo+count, 1)[field] > 0, "overflow on inactive field")
    else:
        require(field is None, "spurious overflow field")
    final = [x+y for x, y in zip(opening, change, strict=True)]
    require(row["sums"] == final, "wrong final ledger")
    lines = [[i, 0, lo, hi, count, code, reserved, *_words(final)]]
    if i == 0:
        lines.append(["controls", 115, 675])
    if code == 7:
        return lines
    if code:
        lines.append([i, 3, lo+count, hi, 0, code, reserved, *_words(final)])
    else:
        k = count//2
        mid = [x+y for x, y in zip(opening, _change(lo, k), strict=True)]
        lines.append([i, 1, lo, lo+k, k, 0, reserved, *_words(mid)])
        lines.append([i, 2, lo+k, hi, count-k, 0, reserved, *_words(final)])
    lines.append(["continuation", i, 15])
    return lines


def _negative(row, i):
    # Exercise every sum and prefix, bypassing the report fingerprint.
    for j in range(8):
        edit = {**row, "sums": row["sums"].copy()}
        if j == 7:
            edit["accepted"] ^= 1
            why = ("wrong accepted range" if row["code"] == 0 else
                   "rejection consumed rows" if row["code"] == 7 else "wrong refusal position")
        else:
            edit["sums"][j] ^= 1
            why = "wrong final ledger"
        try:
            _output(edit, i)
        except ValueError as err:
            require(str(err) == why, "unexpected transcript error")
        else:
            raise ValueError("accepted altered ledger or prefix")


def exercise(root):
    raw = (root / "bridge.json").read_bytes()
    data = json.loads(raw)
    lines = []
    for i, row in enumerate(data["cases"]):
        lines.extend(_output(row, i))
        _negative(row, i)
    outputs = [line for line in lines if isinstance(line[0], int)]
    counts = Counter(line[5] for line in outputs)
    summary = data["all_calls"]
    require(len(outputs) == summary["calls"] == 352 and
            [counts[i] for i in range(8)] == summary["outcomes_by_code"] and
            sum(line[4] for line in outputs) == summary["accepted"] and
            sum(line[6] for line in outputs) == summary["reserved_bytes"], "different totals")
    expected = "".join(" ".join(str(word) for word in line) + "\n" for line in lines).encode()
    require(sha256(expected).hexdigest() == data["stdout_sha256"], "different native transcript")
    probe._compare(probe.expected(audit.run_path(root)), raw)
    return {"calls": len(outputs), "ledger_words": 12*len(outputs), "case_edits": 8*len(data["cases"])}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, required=True)
    args = p.parse_args()
    print(json.dumps(exercise(args.archive), sort_keys=True))
