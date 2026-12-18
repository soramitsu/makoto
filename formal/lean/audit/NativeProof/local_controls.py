"""Exercise local instrumentation and decoding before replaying the logical route."""
import argparse
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import header_capture
import local_capture
from retry_c import require
import transfer_capture


def rejects(check, *args):
    try:
        check(*args)
    except ValueError:
        return
    raise ValueError(f"{check.__name__} accepted a changed input")


def anchors(work):
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        source = transfer_capture.prepare(directory, work)
        harness = (directory/"table_cases.c").read_text()
        parts = header_capture.prepare(directory, source, harness)

    for caller, original in enumerate(parts):
        full = local_capture.instrument(original, bool(caller))
        rejects(local_capture.instrument, full, bool(caller))
        lines, positions = [], set()
        by_site = {site: when for fn, _, when, site, _, _ in local_capture.SITES
                   if (fn == "main") == bool(caller)}
        for raw in full.splitlines(keepends=True):
            if not raw.endswith(local_capture.MARK+"\n"):
                lines.append(raw)
            elif raw.startswith("#include"):
                positions.add(len(lines)-1)
            else:
                site = int(re.search(r"local_sample\(([0-9]+),", raw)[1])
                positions.add(len(lines)-int(by_site[site] == "after"))
        require("".join(lines) == original and len(positions) == (34, 3)[caller], "changed observer layout")
        for index in positions:
            for copies in (0, 2):
                changed = "".join(lines[:index] + lines[index:index+1]*copies + lines[index+1:])
                rejects(local_capture.instrument, changed, bool(caller))


def decoder():
    # Non-local lines have their own decoders. At this boundary only
    # their order and two timestamp fields enter the local records.
    data = bytes(range(48))
    a, b = (int.from_bytes(data[i:i+24], "little") for i in (0, 24))
    left = f"L 1 1 5 128 48 {data.hex()}"
    right = f"L 1 2 41 152 24 {data[24:].hex()}"
    events = ["B 1 0", left, "S 1 1", "E 1 1", "F 1 1", right, "B 2 0", "L 2 0 1 8 24 "+"00"*24]
    rest, rows = local_capture.split(events)
    require(rest == ["B 1 0", "S 1 1", "E 1 1", "F 1 1", "B 2 0"]
            and rows == [[[5, 1, 1, 128, [a, b]], [41, 2, 4, 152, [b]]], [[1, 0, 1, 8, [0]]]] + [[]]*33,
            "wrong field order, tick or marker count")
    bad = [left[:-1], left+"0", left.upper(), left+" ", left+" 0", left.replace("L ", "L  ")]
    for index, values in enumerate([("0", "2", "01"), ("01", "-1", str(2**64)),
                                    ("0", "42", "05"), ("0", "+128", str(2**64)),
                                    ("0", "024", "24", "49")], 1):
        for value in values:
            fields = left.split()
            fields[index] = value
            bad.append(" ".join(fields))
    for changed in bad:
        rejects(local_capture.split, [events[0], changed])
    rejects(local_capture.split, [left])
    rejects(local_capture.split, events[:5]+[right.replace("1 2 ", "1 1 ")])
    rejects(local_capture.split, events+["B 1 0"])
    rejects(local_capture.split, events+["B 4 0"])
    return len(bad)+4


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", required=True, type=Path)
    args = parser.parse_args()
    anchors(args.history)
    print("Rejected omission and duplication of all 36 statement anchors and the include, plus both repeated insertions.")
    print(f"Checked field order and call boundaries. Rejected {decoder()} malformed local logs.")
