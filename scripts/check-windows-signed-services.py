"""Exercise Windows services releases using a separate disposable signing key for each fixture."""
import argparse
import os
from pathlib import Path

from service_releases import ROOT, TARGETS, check_releases


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, default=ROOT / "target/release/kamotsu.exe")
    parser.add_argument("--observer", type=Path, default=ROOT / "target/release/examples/echo_core.exe")
    parser.add_argument("--architecture", required=True, choices=TARGETS["Windows"])
    args = parser.parse_args()
    if os.name != "nt":
        parser.error("requires native Windows")
    check_releases(args.kamotsu, "Windows", args.architecture, args.observer)
