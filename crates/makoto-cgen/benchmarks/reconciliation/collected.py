#!/usr/bin/env python3
"""Generate or measure early kind and collected amount loads against the unchanged matched Rust loop."""
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

import payment_first
import leading

matched = payment_first.matched
SOURCE = payment_first.valid_first.SOURCE
SOURCES = {
    **leading.SOURCES,
    SOURCE: "43c6595be964a8ea2c304c3ba9d50c5ad329b78758f65d63c7c808c7d08b8364",
}
BUILD = matched.Build(
    source="41930ec098fd8b8d4d531bd22d15e8990cfc7ccc5668a635fe8fd79f7c51e306",
    obj="efe83a01c448226013ec00990e966d4721026ee5261ab8914f1ce203e9116608",
    batch="d2b003f65dc8477d59f9f1b4d179100ed50fc7d04dda65b5062df362cf4d5180",
    rust=leading.BUILD.rust,
    text={
        "slices": "d03101b4ae07bb2d25fbce043d761e1a2fc89efa2c085c0eaf6d9ff4c8a6265f",
        "chain": "56338bdf8ccc167816482ca0f3745ec1469ab0e07b3d97e6bf679aa50fa4b390",
        "threshold": "7c68e40384d49d866187c95fe1e581cab701f2e74c46b5162a93434136b92513",
        "edge": "7aae8131aff21232a665c430b617408367cc4113ec073b6d64e803a29be10f31",
    },
)


def prepare(base, dest):
    with TemporaryDirectory() as tmp:
        package = Path(tmp) / "package"
        leading.prepare(base, package)
        path = package / SOURCE
        text = path.read_text()
        # Load both fees before count, with collected first. It feeds
        # both the initial comparison and the payment credit. Keep
        # each bounds check with its read and the call arguments fixed.
        count = "            let n = count[i];\n"
        fee = "            let s = scheduled[i];\n"
        paid = "            let c = collected[i];\n"
        matched.require(text.count(count + fee + paid) == 1, "ambiguous fast row")
        path.write_text(text.replace(count + fee + paid, paid + fee + count))
        matched.require(matched.mixes.digest(path) == SOURCES[SOURCE], "changed collected load")
        shutil.copytree(package, dest)


if __name__ == "__main__":
    payment_first.main(prepare, BUILD, __doc__)
