#!/usr/bin/env python3
"""Reject changes to closed-call bounds, branches, canary memory, and call identity."""

import argparse
import json
import subprocess
import tempfile
from pathlib import Path

from core_closed import CONTRACTS, run
from core_expr import Unsupported
from macho import Image


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--core", type=Path, required=True)
    p.add_argument("--object", type=Path, required=True)
    args = p.parse_args()
    core = json.loads(args.core.read_bytes())
    img = Image(args.object)
    entries = img.core_entries(core)
    tests = [
        (33, 0x97FFFCD4, 0x97FFFCD5, "alter closed call destination"),
        (33, 0xD10007A8, 0xD10087A8, "borrow below the private frame"),
        (84, 0x528008A1, 0x528008C1, "read beyond declared CRC input"),
        (136, 0x3C9D03A0, 0x3C9E03A0, "overwrite stack canary with a vector store"),
        (136, 0x910083E8, 0x9101C3E8, "place indirect return over saved registers"),
    ]
    with tempfile.TemporaryDirectory(prefix="closed-native-negatives-") as tmp:
        d = Path(tmp)
        for n, (fid, original, replacement, label) in enumerate(tests):
            start, body = entries[fid]
            off = body.index(original.to_bytes(4, "little")) + start - img.text.addr + img.text.offset
            changed = bytearray(img.data)
            changed[off : off + 4] = replacement.to_bytes(4, "little")
            path = d / "invalid.dylib"
            path.write_bytes(changed)
            fn = core["fns"][fid]["name"]
            try:
                run(Image(path), core, d / str(n), CONTRACTS, {fn["module"] + "::" + fn["name"]})
            except Unsupported as e:
                print("Rejected", label, str(e), flush=True)
            except subprocess.CalledProcessError as e:
                if e.returncode != 1 or "lean" not in e.cmd:
                    raise
                print("Rejected", label, "(unprovable universal obligation)", flush=True)
            else:
                raise ValueError("accepted " + label)


if __name__ == "__main__":
    main()
