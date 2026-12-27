"""Expose the existing Mach-O and symbolic engines to the native transfer checker."""

from dataclasses import asdict
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[1] / "examples/norito/benchmark"))
from macho import Image
from release.encoder.engines import invoke, unique
from rust_reference import check_reference


def observe(binary):
    image = Image(binary)
    text = image._segment_named("__TEXT")
    link = image._segment_named("__LINKEDIT")
    entries = {}
    for name in ("_makoto_encode_prepared", "_mk_crc64_update"):
        addr, instructions = image.symbol(name)
        entries[name] = [addr, instructions.hex()]
    return {
        "text_size": image.text.size,
        "text_address": text[1],
        "text_offset": text[3],
        "link_offset": link[3],
        "link_size": link[4],
        "sections": [asdict(s) for s in image.sections],
        "segments": image.segments,
        "dylibs": image.dylibs,
        "bindings": [[pc, *binding] for pc, binding in sorted(image.bind_names.items())],
        "rebases": sorted(image.rebases),
        "patches": sorted(image.patches),
        "exports": image.exports.hex(),
        "starts": image.starts,
        "data_in_code": image.data_in_code,
        "entries": entries,
        "crc_table": image.address("_mk_crc64_byte"),
    }


def emit(path, value):
    path.write_text(json.dumps(value, sort_keys=True, separators=(",", ":")))


def observations(folder):
    # Exclude ambiguous object fields before looking up the archived claims.
    json.loads((folder / "prior").read_bytes(), object_pairs_hook=unique)
    for binary in ("original", "candidate"):
        emit(folder / (binary + ".model"), observe(folder / binary))
    for binary, core in (("original", "prior.library"), ("candidate", "library"), ("candidate", "program")):
        invoke("obligation", folder / binary, folder / (core + ".info"), folder / core, folder / (core + ".goal"))


if __name__ == "__main__":
    if sys.argv[1] == "rust":
        log, checkout, rlib, output = map(Path, sys.argv[2:])
        emit(output, check_reference(log, checkout, rlib))
    else:
        observations(Path(sys.argv[1]))
