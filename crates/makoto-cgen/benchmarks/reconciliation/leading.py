#!/usr/bin/env python3
"""Generate or measure the kind-first load schedule against the unchanged matched Rust loop."""
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

import payment_first
import residual

matched = payment_first.matched
SOURCE = payment_first.valid_first.SOURCE
SOURCES = {
    **residual.SOURCES,
    SOURCE: "a0003c37ddf2c6050bee5afe9dc6e8fc9280d6382f26334ba8aec726c667136d",
}
BUILD = matched.Build(
    source="ed318af8aa171b5221e582bbeb093e371e89fd0f64ae2675e91b3b473fcd39be",
    obj="c6f1a1cd8c72d5c4373b2b471c56cc657180f130198e9e87acb06e3d32e95884",
    batch="9baf39932e17a3bc5dd23e142d7857de4ec81f5c544c26f7792f59b8c6a367e1",
    rust=residual.BUILD.rust,
    text={
        "slices": "8a58151fd2adbbdc6e5db69678eb5af925feb8c3e0dca26315e1d619582135e7",
        "chain": "291fffe3440dd52d068f93aeeda331c8e585a4a28c4de9fc82b33dd1c9d04eec",
        "threshold": "8c7eafd9d4041c641c349c9276fcd6bd623ae28c8d3c431aa62f72f7f24196d4",
        "edge": "6469244c4cfac99214c20cecaf290157b58a184f4f44d8e18dc10b624cb50693",
    },
)


def prepare(base, dest):
    with TemporaryDirectory() as tmp:
        package = Path(tmp) / "package"
        residual.prepare(base, package)
        path = package / SOURCE
        text = path.read_text()
        # Both reads are bounded by shape_ok. Start the load that feeds
        # the kind branch first, keeping each bound token with its load.
        count = "            let n = count[i];\n"
        kind = "            let k = kind[i];\n"
        matched.require(text.count(count + kind) == 1, "ambiguous fast row")
        path.write_text(text.replace(count + kind, kind + count))
        matched.require(matched.mixes.digest(path) == SOURCES[SOURCE], "changed kind-first kernel")
        shutil.copytree(package, dest)


if __name__ == "__main__":
    payment_first.main(prepare, BUILD, __doc__)
