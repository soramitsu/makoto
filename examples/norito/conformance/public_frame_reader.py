"""Compare Makoto frame::open_frame with Rust's structural and typed Norito readers on Darwin ARM64."""

import csv
from pathlib import Path

from public_string_abi import run_replay

ENTRY = "frame::open_frame"
ALIGNMENTS = (8, 16, 64, 128)
LAYOUTS = ("Fixed", "Compact", "Dense")
SIZES = (0, 1, 7, 15, 16, 17, 118, 119, 120, 127, 128, 255, 256, 16383, 16384, 65535)
INVALID_FRAMES = {
    "magic", "major", "minor", "flags", "compression", "schema", "length_lo", "length_hi",
    "checksum_lo", "checksum_hi", "payload_first", "payload_last", "truncate_empty",
    "truncate_magic", "truncate_header", "truncate_at_header", "truncate_before_payload",
    "truncate_last", "trailing_frame_byte",
}
ABI_REFUSALS = {"abi_align_zero", "abi_align_nonpower", "abi_used_beyond_capacity",
                "abi_short_schema", "abi_wrong_schema"}
INVALID_STRINGS = {"no_payload", "bad_utf8", "short_string", "trailing_string_byte"}


def check_reader_abi(core, names):
    types = {}
    for index, declaration in enumerate(core["types"]):
        kind, body = next(iter(declaration.items()))
        types[body["name"]["module"], body["name"]["name"]] = ({kind: index}, body)

    layout, layout_def = types["payload", "Layout"]
    frame, frame_def = types["frame", "Frame"]
    size = {"Int": "Usize"}
    span = {"Slice": {"Int": "U8"}}
    fields = [(f["name"], f["ty"]) for f in frame_def["fields"]]
    if "Enum" not in layout or layout_def["variants"] != ["Fixed", "Compact", "Dense"]:
        raise ValueError("different native Layout representation")
    if "Struct" not in frame or fields != [("start", size), ("layout", layout)]:
        raise ValueError("different native Frame representation")
    f = core["fns"][names[ENTRY]]
    params = [(p["mode"], f["locals"][p["local"]]["ty"]) for p in f["params"]]
    if not f["public"] or f["ret"] != {"Option": frame} or params != [("Ref", span), ("Value", size)] * 2:
        raise ValueError("different public signature for " + ENTRY)


def reader_summary(observations):
    with observations.open(newline="") as stream:
        rows = list(csv.DictReader(stream))
    expected = set()
    for layout in LAYOUTS:
        for alignment in ALIGNMENTS:
            singles = INVALID_FRAMES | INVALID_STRINGS | ABI_REFUSALS | {"other_type_alignment"}
            if layout != "Dense" and alignment > 8:
                singles |= {"padding_first", "padding_last"}
            expected.update((layout, alignment, kind, None) for kind in singles)
            expected.update((layout, alignment, kind, n)
                            for kind in ("valid", "unused_capacity") for n in SIZES)
    keys = {(r["layout"], int(r["encoded_alignment"]), r["case"],
             int(r["corpus_bytes"]) if r["case"] in ("valid", "unused_capacity") else None) for r in rows}
    if expected != keys or len(rows) != len(expected):
        raise ValueError("incomplete native reader coverage")
    for row in rows:
        kind = row["case"]
        if kind in ABI_REFUSALS:
            if row["makoto_frame"] != "false" or any(row[k] != "na" for k in ("rust_frame", "rust_string", "rust_payload_string")):
                raise ValueError("incorrect Makoto-only ABI refusal")
            continue
        if row["rust_frame"] != row["makoto_frame"]:
            raise ValueError("structural readers disagree")
        if row["makoto_frame"] == "true":
            align, used = int(row["requested_alignment"]), int(row["used"])
            start = 40 if row["layout"] == "Dense" else (40 + align - 1) // align * align
            if (int(row["start"]), int(row["payload_length"])) != (start, used - start):
                raise ValueError("incorrect payload range")
    return {
        "cases": len(rows), "layouts": LAYOUTS, "alignments": ALIGNMENTS, "text_lengths": SIZES,
        "structural_agreements": sum(r["rust_frame"] != "na" for r in rows),
        "structurally_accepted": sum(r["makoto_frame"] == "true" for r in rows),
        "structurally_rejected": sum(r["rust_frame"] == "false" for r in rows),
        "makoto_only_abi_refusals": sum(r["case"] in ABI_REFUSALS for r in rows),
        "structurally_valid_invalid_strings": sum(r["case"] in INVALID_STRINGS for r in rows),
        "valid_strings_exceeding_rust_view_padding_limit": sum(
            r["rust_payload_string"] == "true" and r["rust_string"] == "false" for r in rows),
        "preserved_input_and_schema": len(rows),
    }


if __name__ == "__main__":
    result = run_replay(Path(__file__).resolve(), __doc__, (ENTRY,), check_reader_abi, reader_summary)
    print(f"{result['cases']} reader cases passed with {result['structural_agreements']} Rust frame comparisons")
