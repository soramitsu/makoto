"""Check an independent Lean kernel proof of the release ARM64 writer at every fitted offset."""

import argparse
import json
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.header_writer import word_projection
from release.kernel_header_word import BODY, IMAGE_SHA

ARCHIVED_SOURCE = "abca93a1d7c11874421c07f991637dfde2c51437c42dd2f417db8dccb1d4e67b"
AUDIT = "run_cmd checkCoreAxioms `FrameWordRange.normal true"
THEOREM = "FrameWordRange.normal"


def replacement_source(archived_source: str) -> str:
    """Return the release module with its exact declarations and a proof without native reflection."""
    require(sha(archived_source.encode()) == ARCHIVED_SOURCE, "unexpected archived FrameWordRange source")
    require(archived_source.count(BODY) == 1 and archived_source.count(AUDIT) == 1,
            "unexpected variable-offset word proof or audit")
    body = (HERE / "frame_word_range_kernel.lean.inc").read_text()
    return (archived_source.replace(BODY, body).replace(AUDIT, AUDIT.replace("true", "false"))
            + f"\n#print axioms {THEOREM}\n")


def check(image_path, core_path, archive_path, prepared_receipt, out):
    image = Image(image_path)
    core_bytes = core_path.read_bytes()
    receipt = json.loads(prepared_receipt.read_bytes())
    require(sha(image.data) == receipt["image_sha256"] == IMAGE_SHA, "different prepared CRC image")
    require(sha(core_bytes) == receipt["signed"]["checked_core_sha256"], "different signed Core")
    core = json.loads(core_bytes)
    archived = archive_path.read_text()
    require(word_projection(image, core, True) == archived, "archived word range differs from linked routine")
    source = replacement_source(archived)
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    checked = compile_module(out, "FrameWordRange", source, [out])

    # A separate Lean search path loads the actual archived module. The candidate namespace
    # is distinct there so both full theorem types and run definitions coexist for the comparison.
    compare_dir = out / "interface"
    compare_dir.mkdir(exist_ok=True)
    namespaced = source.replace("FrameWordRange", "KernelFrameWordRange")
    compare = """import FrameWordRange
""" + namespaced + """
open Lean in
run_cmd do
  let env ← getEnv
  let some (.thmInfo original) := env.find? `FrameWordRange.normal | throwError "missing archive"
  let some (.thmInfo replacement) := env.find? `KernelFrameWordRange.normal | throwError "missing replacement"
  let same ← Elab.Command.liftTermElabM <| Meta.isDefEq original.type replacement.type
  unless same do throwError "the variable-offset word theorem changed type"
example (cap off val j : BitVec 64) (old : BitVec 8) :
    FrameWordRange.run cap off val j old = KernelFrameWordRange.run cap off val j old := rfl
"""
    compared = compile_module(compare_dir, "FrameWordRangeInterface", compare, [compare_dir, archive_path.parent.resolve()])
    index, = (i for i, f in enumerate(core["fns"]) if f["name"] == {"module": "frame", "name": "write_word"})
    pc, code = image.core_entries(core)[index]
    original, altered = 0xF8216902, 0xF8216901
    ops = words(code)
    require(ops.count(original) == 1, "unique source-value store missing from word routine")
    at = pc + 4 * ops.index(original)
    offset = image.text.offset + at - image.text.addr
    damaged = bytearray(image.data)
    require(int.from_bytes(damaged[offset:offset + 4], "little") == original, "unexpected store file offset")
    struct.pack_into("<I", damaged, offset, altered)
    image_file = out / "changed-store.macho"
    image_file.write_bytes(damaged)
    changed = word_projection(Image(image_file), core, True)
    require(changed != archived, "different register did not change word range projection")
    control = (changed.partition("theorem normal")[0].replace("FrameWordRange", "ChangedFrameWordRange")
               + """theorem counterexample :
    (run 40 17 165 17 0).1 = true ∧ (run 40 17 165 17 0).2 = 17 ∧ (run 40 17 165 17 0).2 ≠ 165 := by decide
end ChangedFrameWordRange
#print axioms ChangedFrameWordRange.counterexample
""")
    controls = compile_module(out, "ChangedFrameWordRange", control, [out])
    boundaries = """import FrameWordRange
namespace FrameWordRange
private def limit : BitVec 64 := 0xffffffffffffffff
theorem fittedExtremes :
    (run 8 0 0x1020304050607080 0 37).2 = 128 ∧
    (run limit (limit-8) 0x1020304050607080 (limit-8) 37).2 = 128 ∧
    (run limit (limit-8) 0x1020304050607080 (limit-1) 37).2 = 16 ∧
    (run limit (limit-8) 0x1020304050607080 (limit-9) 37).2 = 37 ∧
    (run limit (limit-8) 0x1020304050607080 limit 37).2 = 37 := by decide
end FrameWordRange
"""
    boundary = compile_module(out, "FrameWordRangeBoundaries", boundaries, [out])
    log = (out / "FrameWordRange-axioms.log").read_text()
    require("[propext, Classical.choice, Quot.sound]" in log, "unexpected variable-offset proof dependencies")
    result = {
        "image_sha256": sha(image.data), "core_sha256": sha(core_bytes), "signed": receipt["signed"],
        "theorem": THEOREM, "domain": "arbitrary unsigned offset and capacity with off ≤ cap and 8 ≤ cap-off",
        "bytes": 8, "archived_source_sha256": ARCHIVED_SOURCE, "source_sha256": checked,
        "olean_sha256": sha((out / "FrameWordRange.olean").read_bytes()), "interface_comparison_sha256": compared,
        "axioms": ["propext", "Classical.choice", "Quot.sound"], "native_reflection_axioms": 0,
        "boundary_source_sha256": boundary, "word_function_sha256": sha(code),
        "mutation": {"pc": at, "original": original, "changed": altered, "image_sha256": sha(damaged),
                     "counterexample_source_sha256": controls, "actual": 17, "expected": 165},
    }
    write_json(out / "frame-word-range.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("image", "core", "archive", "prepared_receipt", "out"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    check(args.image, args.core, args.archive, args.prepared_receipt, args.out)
