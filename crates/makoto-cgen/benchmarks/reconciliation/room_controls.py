#!/usr/bin/env python3
"""Read an archived boundary comparison of the original and matched Rust loops.

Run python3.12 -OB room_controls.py EDGE --baseline ARCHIVE. The fresh check of
the same 4,674 batches is `driver/build.sh`, then `measure capacity NAME`.
"""

import argparse
import json
from pathlib import Path

import mixes


EXPECTED = "4674 batches, 3742517 accepted rows, outcomes 0..6 [3431, 28, 28, 28, 544, 587, 28]\n"
# Length and digest of the archived driver around its copy of the original loop.
HEAD = 157, "025e49fe4cc79d14e93812f31cf9d84968012fbba8667df9021b4c11f631f629"
TAIL = 6591, "85fd80c9a755ce4bb5416a6324eaac25714cc7ff2028fdf4e3f85d538713f088"


def driver(base, edge):
    """Return the retained driver once its text is bound to the archived reference."""
    return mixes.spliced(edge / "main.rs", base, HEAD, TAIL, "changed boundary driver")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("edge", type=Path, help="retained boundary comparison")
    parser.add_argument("--baseline", type=Path, required=True, help="primary payment or headroom archive")
    args = parser.parse_args()
    print(json.dumps(dict(driver=driver(args.baseline, args.edge).decode(), expected=EXPECTED)))


if __name__ == "__main__":
    main()
