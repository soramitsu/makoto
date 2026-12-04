"""Check that the release container lifts reject mutations of guarded effects and returns."""

import argparse
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from flow import linkage
from length_write import Trace
from macho import Image
from release import container_arrays, container_bulk, container_collections, container_readers
from release import container_tags, container_writers
from utf8 import Routine


def check(image, core):
    entries = image.core_entries(core)
    funcs = {f["name"]["module"] + "::" + f["name"]["name"]: entries[i] for i, f in enumerate(core["fns"])
             if i in entries}
    prefix = funcs["payload::get_prefix"][0]
    stubs, _ = linkage(image)

    def writer(r):
        container_writers.execute(r, Trace(2, "fit", True), "put_prefix", 1, False, False, False)

    def collection(r):
        s = container_collections.ReleaseState("next_entry", 1, 1, 1, 1, -1, 1, 0, 1, 1)
        s.exec(r, prefix)
        s.verify()

    cases = (
        ("lost continuation bit", "payload::put_prefix", 0x50, 1 << 16, writer),
        ("incorrect final cursor", "payload::put_prefix", 0xc4, 1 << 10, writer),
        ("missing tenth-byte guard", "payload::get_prefix", 0x44, 1, container_readers.decoder),
        ("wrong tagged prefix target", "payload::get_tagged", 0xa8, 1,
         lambda r: container_tags.tagged_case(r, prefix, ("get_tagged", 1, 1, -1, -1, 1, 1))),
        ("premature map success", "collections::next_entry", 0xb8, 1, collection),
        ("reversed fixed header bytes", "payload::read_array", 0x9c, 1 << 10, container_arrays.read_paths),
        ("nonzero fixed padding", "payload::write_array", 0x230, 1, container_arrays.write_paths),
        ("incorrect Text memcpy call", "text::write", 0x224, 1, lambda r: container_bulk.copy_tail(r, True, stubs)),
    )
    for label, name, pc, mask, lift in cases:
        base, data = funcs[name]
        lift(Routine(base, data))
        mutated = bytearray(data)
        struct.pack_into("<I", mutated, pc, struct.unpack_from("<I", mutated, pc)[0] ^ mask)
        try:
            lift(Routine(base, mutated))
        except (ValueError, KeyError, TypeError):
            continue
        raise AssertionError("accepted release container mutation: " + label)
    return [case[0] for case in cases]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("image", type=Path)
    parser.add_argument("core", type=Path)
    args = parser.parse_args()
    print("Rejected " + ", ".join(check(Image(args.image), json.loads(args.core.read_bytes()))))
