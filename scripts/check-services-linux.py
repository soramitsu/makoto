#!/usr/bin/env python3
"""Exercise test-signed services releases on Linux with LLVM and musl."""
import argparse
from pathlib import Path
import platform

from service_releases import PACKAGES, ROOT, TARGETS, check_releases


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, default=ROOT / "target/makoto/bin/kamotsu")
    parser.add_argument("--observer", type=Path, help="makotoc of the same build, which emits the Core for the delivery audit")
    parser.add_argument("--package", choices=PACKAGES, help="check one package and its locked rebuild (default: all)")
    args = parser.parse_args()
    machine = platform.machine()
    if platform.system() != "Linux" or machine not in TARGETS["Linux"]:
        parser.error("requires Linux ARM64 or x86-64")
    check_releases(args.kamotsu, "Linux", machine, args.observer, package=args.package)
