"""Negative controls for image linkage, stack invariants and Text copying."""

import argparse
import json
from pathlib import Path
import struct
import subprocess
import tempfile

from flow import annotate, linkage, words
from macho import Image, require
import text_copy


def tests(path, corefile):
    img = Image(path)
    core = json.loads(corefile.read_bytes())
    entries = img.core_entries(core)
    ids = {f["name"]["module"] + "::" + f["name"]["name"]: n for n, f in enumerate(core["fns"])}
    copy_pc, code = entries[ids["text::copy"]]
    result = []

    def changed(name, offset, data, check):
        with tempfile.TemporaryDirectory(prefix="norito-image-control-") as tmp:
            mutant = bytearray(img.data)
            mutant[offset : offset + len(data)] = data
            file = Path(tmp) / "library.dylib"
            file.write_bytes(mutant)
            try:
                check(file, Path(tmp))
            except (ValueError, subprocess.CalledProcessError):
                result.append(name)
                return
        raise ValueError("accepted mutation " + name)

    def check_table(file, _):
        Image(file).core_entries(core)

    section = img._section("__DATA_CONST", "__const")
    row = section.offset + img.address("_makoto_core_entries") - section.addr + 8 * ids["text::copy"]
    changed(
        "entry points to a different Core function",
        row,
        struct.pack("<Q", entries[ids["text::write"]][0]),
        check_table,
    )
    changed("nonzero intrinsic entry", section.offset, struct.pack("<Q", copy_pc), check_table)
    changed("wrong architecture", 4, struct.pack("<I", 0x01000007), check_table)

    def check_flow(file, _):
        image = Image(file)
        imports, probes = linkage(image)
        body = image.core_entries(core)[ids["text::copy"]][1]
        annotate(copy_pc, words(body), set(image.starts), imports, probes)

    off = img.text.offset + copy_pc - img.text.addr

    def insn(name, n, w, check):
        changed(name, off + 4 * n, struct.pack("<I", w), check)

    insn("RET with a live stack frame", 1, 0xD65F03C0, check_flow)
    insn("unbound indirect branch", 10, 0xD61F0000, check_flow)
    insn("outside call target", 37, 0x97FFFFFF, check_flow)

    # These changes retain the same program shape. Only semantic checks reject them.
    def semantic(file, tmp):
        text_copy.run(Image(file), core, tmp)

    insn("move copy length from the wrong register", 36, 0xAA0103E2, semantic)
    insn("ignore the destination offset", 10, 0x8B1F0120, semantic)
    require(len(result) == 8, "incomplete controls")
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("image", type=Path)
    p.add_argument("core", type=Path)
    a = p.parse_args()
    for item in tests(a.image, a.core):
        print("Rejected", item)
