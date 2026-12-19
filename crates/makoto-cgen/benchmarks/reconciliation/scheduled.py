#!/usr/bin/env python3
"""Generate or measure early kind and scheduled amount loads against the unchanged matched Rust loop."""
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

import payment_first
import leading

matched = payment_first.matched
SOURCE = payment_first.valid_first.SOURCE
SOURCES = {
    **leading.SOURCES,
    SOURCE: "a7cc87c9c21e0a9e48e757755c7be4c05611a93f6ff40b3ad3a72c0a2a7ab1c5",
}
BUILD = matched.Build(
    source="863f00e70193da05f70853a4206954126f69ca388516628985e87adc41a84a35",
    obj="f3db60ac6c15c6a7e4c0b708b2e735341762ffb99e258283f83cc5d495135a99",
    batch="c14b21ecaa8efea63cb66b492cf792366a5e9041b2ac6889e5c48d3dbeab4760",
    rust=leading.BUILD.rust,
    text={
        "slices": "eb698ec01a76717c906efd866a96584efdcb24b68d1f39921283c052d9fd8c92",
        "chain": "cdd69baa836bc8a04b09b72d7e9e3a84ce6a8a5fdbd96774b8e58b478e1f7091",
        "threshold": "902eeaed33f4364aa0971cb4ea2f3122fcc35cf516a67c4036a8ad55ee8f030b",
        "edge": "183a98f529ca53f9a46168405ad75b62c6e77fc79f9b8ac0a4b986bdd51885c5",
    },
)


def prepare(base, dest):
    with TemporaryDirectory() as tmp:
        package = Path(tmp) / "package"
        leading.prepare(base, package)
        path = package / SOURCE
        text = path.read_text()
        # Both indices use shape_ok. Get scheduled[i] in flight before
        # count[i] as the payment path checks s == c before using n.
        count = "            let n = count[i];\n"
        fee = "            let s = scheduled[i];\n"
        matched.require(text.count(count + fee) == 1, "ambiguous fast row")
        path.write_text(text.replace(count + fee, fee + count))
        matched.require(matched.mixes.digest(path) == SOURCES[SOURCE], "changed scheduled load")
        shutil.copytree(package, dest)


if __name__ == "__main__":
    payment_first.main(prepare, BUILD, __doc__)
