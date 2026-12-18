#!/usr/bin/env python3
"""Generate or measure the residual-credit kernel against the unchanged matched Rust loop."""
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

import payment_first

matched = payment_first.matched
SOURCE = payment_first.valid_first.SOURCE
SOURCES = {
    **payment_first.SOURCES,
    SOURCE: "9af9392c84977536bc5c219c0e4fcb424b7d6410f5384db19f8c8343044cdb45",
}
BUILD = matched.Build(
    source="ef1ba71f3362d8cdfa3e40a765e4e7d7b98079a60e2e0939185c3781be7012c5",
    obj="5af09e58373389db3cf3ab6e75eedaa0eec76737f7c1aeace1752d18d08b64b7",
    batch="6ed1ba9ee33c19c0bc461e68286f27493caf2a75333586ff72831f9a99062c59",
    rust=payment_first.BUILD.rust,
    text={
        "slices": "a3cb5acff9a873c7a9e7523f652a4832cebb03493e4fe7a64eef7d9cd6fa8354",
        "chain": "dc96afec452d9dc0252dbc7fe3f686ee965d815f9d54419ab3a355dad701037a",
        "threshold": "8276f0b0c49ee32a258179788ff163b1ee94f92e10b01d2fdc623a7862e4ed5f",
        "edge": "907f2d3a8b348939238dc979b662a707d400d91410817ee1fde360170f681255",
    },
)


def prepare(base, dest):
    with TemporaryDirectory() as tmp:
        package = Path(tmp) / "package"
        payment_first.prepare(base, package)
        path = package / SOURCE
        text = path.read_text()
        original = "let held: u64 = if payment { 0 } else { c };"
        matched.require(text.count(original) == 1, "ambiguous maintenance credit")
        # The preceding select makes paid either c or zero. This subtraction
        # still has to discharge the ordinary Makoto underflow obligation.
        path.write_text(text.replace(original, "let held: u64 = c - paid;"))
        matched.require(matched.mixes.digest(path) == SOURCES[SOURCE], "changed residual kernel")
        shutil.copytree(package, dest)


if __name__ == "__main__":
    payment_first.main(prepare, BUILD, __doc__)
