"""Check the release frame header, readers, writers and their closed source fixtures."""

import frame_closed
import frame_read
import frame_write
import header_write
from macho import require
from release import control_bounds, streaming_header, streaming_range, streaming_range_contract


def run(image, core, out, *, imagefile=None, corefile=None, definitions=None):
    header = header_write.run(image, core, out / "header")
    writers = frame_write.run(image, core, out / "write")
    readers = frame_read.run(image, core, out / "read")
    fixtures = frame_closed.run(image, core, out / "closed")
    rows = [header, *writers, *readers, *fixtures]
    if any(f["name"] == {"module": "frame", "name": "inspect_header_bounded"} for f in core["fns"]):
        require(all((imagefile, corefile, definitions)), "streaming source bridge needs the exact release inputs")
        control_bounds.prove(image, core, out / "bounds")
        checked = streaming_header.run(image, core, out / "bounded", out / "bounds")
        rows += [
            {"name": "frame::inspect_header", "reachable_words": 2,
             "assumes": ["inspect_header_bounded"], "domain": checked["domain"]},
            {"name": "frame::inspect_header_bounded", "reachable_words": checked["reachable_header_words"],
             "assumes": ["read_word"], "domain": checked["domain"]},
        ]
        crc = streaming_range.run(image, core, out / "range")
        bridge = streaming_range_contract.run(imagefile, corefile, definitions, out / "range", out / "range-source")
        require(crc["image_sha256"] == checked["image_sha256"] == bridge["image_sha256"],
                "streaming proof images differ")
        rows.append({"name": crc["name"], "reachable_words": len(image._function_bytes(crc["start"])) // 4,
                     "assumes": [], "domain": crc["domain"], "theorem": bridge["theorem"]})
    # The shared verifier independently proves the two word routines and the
    # linked CRC helper. Darwin bzero is the specified external memory operation.
    for row in rows:
        entries = []
        for name in row["assumes"]:
            if name == "Darwin bzero contract":
                continue
            if name in ("crc", "_mk_crc64_xz_copy"):
                row["requires_helpers"] = ["_mk_crc64_xz_copy"]
                continue
            name = name.removeprefix("certified ")
            entries.append(name if "::" in name else "frame::" + name)
        row["requires_entries"] = sorted(entries)

    names = {r["name"] for r in rows}
    expected = {
        "frame::" + f["name"]["name"] for f in core["fns"]
        if f["name"]["module"] == "frame" and f["name"]["name"] not in
        ("payload_start", "extend_crc", "crc64_xz", "read_word", "write_word")
    }
    require(len(names) == len(rows) and names == expected, "incomplete release frame proofs")
    return rows
