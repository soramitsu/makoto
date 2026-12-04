"""Compose the linked SHA compression, streaming, digest and closed-test proofs."""

from macho import require
import sha_compress
import sha_digest
import sha_final
import sha_initial
import sha_padding
import sha_test_entries
import sha_update


def run(image, core, out):
    rows = []
    proved = set()
    for name, checker in (
        ("padding", sha_padding.run),
        ("initial", sha_initial.run),
        ("compress", sha_compress.run),
        ("update", sha_update.run),
        ("final", sha_final.run),
        ("digest", sha_digest.run),
        ("tests", sha_test_entries.run),
    ):
        stage = out / ("sha-" + name)
        group = checker(image, core, stage, proved) if name == "tests" else checker(image, core, stage)
        for row in group:
            require(set(row.get("requires_entries", [])) <= proved, "unproved SHA callee in " + row["name"])
            require(row["name"] not in proved, "duplicate SHA proof")
            proved.add(row["name"])
        rows.extend(group)

    expected = {
        f["name"]["module"] + "::" + f["name"]["name"] for f in core["fns"]
        if f["name"]["module"] in ("sha2", "sha256", "sha512") and f["name"]["name"] != "rotate_right"
    }
    require(proved == expected, "missing release SHA entries")
    return rows
