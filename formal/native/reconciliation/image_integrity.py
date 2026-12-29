#!/usr/bin/env python3
"""Snapshot the retained collected-first links for the native image reader.

Keep the host interface shared by the ARM proof drivers. The independent
Makoto reader checks the Mach-O profile, dyld streams, signed pages and
restricted Lean module. Verify the proof separately with Lean and leanchecker.
"""
import argparse
import json
import os
from pathlib import Path
import stat
import struct
import sys

HERE = Path(__file__).resolve().parent
LINKS = HERE / "image_fields/links.sha256"
sys.path.insert(0, str(HERE.parent))
from core_binding import run_checker
sys.path.pop(0)

# These names are also used by the independent vector and timing readers.
BASE = 1 << 32
_PINS = LINKS.read_text(encoding="ascii").splitlines()
PRIMARY, REPEAT = _PINS[:2]
REPLICAS = tuple(_PINS[2:8])
SLICES = tuple(_PINS[8:])
REGIONS = {
    "closure": (b"__RNCNvNtCshXqY3UYjyfD_4main6corpus3runs_0B5_", 0x3080, 281),
    "adapter": (b"__RNvNtNtCshXqY3UYjyfD_4main6corpus3ffi12record_batch", 0x1098c, 77),
    "batch": (b"_makoto_23niue_fee_reconciliation_14reconciliation_record_batch", 0x449d0, 989),
    "panic": (b"__RINvNtCsgtPOCBgevO_4core9panicking13assert_failedTyhEBL_ECshXqY3UYjyfD_4main",
              0x45b78, 9),
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def snapshot(path, limit):
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK)
    with os.fdopen(fd, "rb") as f:
        info = os.fstat(fd)
        require(stat.S_ISREG(info.st_mode) and 0 < info.st_size <= limit, "file size or type")
        data = f.read(limit + 1)
    require(len(data) == info.st_size, "short or changed file")
    return data


def words(data, pos, n):
    return struct.unpack_from(f"<{n}I", data, pos)


def native(options, *inputs):
    return json.loads(run_checker("reconciliation/image_fields", options, inputs))


def check_signature(data, limit, *, executable_size=0x49920):
    return native(["signature", str(limit), str(executable_size)], data)


def slice_links(paths):
    images = [snapshot(path, 444904) for path, _ in zip(paths, SLICES, strict=True)]
    return native(["slices", LINKS], *images)


def check_lean(source, data, bodies):
    return native(["source"], source, data, bodies["closure"], bodies["adapter"], bodies["batch"])


def verify(data):
    report = native(["verify"], data)
    bodies = {name: data[off:off+4*n] for name, (_, off, n) in REGIONS.items()}
    return report, bodies


def audit(image, repeat, proof, replicas=(), *, mutations=False):
    """Pass only bounded regular-file snapshots to the native reader."""
    source = snapshot(Path(proof)/"LinkedMachImage.lean", 1_200_000)
    # Check the primary link before rejecting an oversized replica list,
    # without opening any of the unexpected archive entries.
    count = min(len(replicas), len(REPLICAS) + 1)
    paths = (image, repeat, *replicas) if count <= len(REPLICAS) else (image,)
    images = [snapshot(path, 0x84000) for path in paths]
    return native(["audit", LINKS, str(count), str(int(mutations))], source, *images)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("image", "repeat", "proof"):
        parser.add_argument("--"+flag, type=Path, required=True)
    parser.add_argument("--replica", dest="replicas", action="append", default=[], type=Path)
    parser.add_argument("--mutations", action="store_true")
    print(json.dumps(audit(**vars(parser.parse_args())), indent=2))

