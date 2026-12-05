"""Replace the native-reflection proof for the fixed header word store and check its exact ARM64 projection."""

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

ARCHIVED_SOURCE = "1149d60d5e0679c2f743a8b5cc414d83ff378a56ab96a1f2cf64a05742e8e700"
IMAGE_SHA = "25b4ccf4b1b1364ea2479dfe7aae998ab6f159b6ad8a9695d0fa4e6066e268cb"
THEOREM = "HeaderWordStore.normal"
BODY = ("  unfold run\n"
        "  bv_decide (config := {binaryProofs := false,trimProofs := false,timeout := 180})\n")
AUDIT = "run_cmd checkCoreAxioms `HeaderWordStore.normal true"


def replacement_source(archived_source: str) -> str:
    """Return the full drop-in module with the same definitions, theorem type and a strict axiom audit."""
    require(sha(archived_source.encode()) == ARCHIVED_SOURCE, "unexpected archived HeaderWordStore source")
    require(archived_source.count(BODY) == 1 and archived_source.count(AUDIT) == 1,
            "unexpected fixed word proof or audit")
    proof = (HERE / "header_word_store_kernel.lean.inc").read_text()
    return (archived_source.replace(BODY, proof).replace(AUDIT, AUDIT.replace("true", "false"))
            + f"\n#print axioms {THEOREM}\n")


def check(image_path, core_path, archive_path, prepared_receipt, out):
    image = Image(image_path)
    core_bytes = core_path.read_bytes()
    receipt = json.loads(prepared_receipt.read_bytes())
    require(sha(image.data) == receipt["image_sha256"] == IMAGE_SHA, "different prepared CRC image")
    require(sha(core_bytes) == receipt["signed"]["checked_core_sha256"], "different signed Core")
    core = json.loads(core_bytes)
    archived = archive_path.read_text()
    require(word_projection(image, core) == archived, "archived word store differs from machine projection")
    source = replacement_source(archived)
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    paths = [out]
    checked = compile_module(out, "HeaderWordStore", source, paths)
    require("[propext, Quot.sound]" in (out / "HeaderWordStore-axioms.log").read_text(),
            "unexpected dependencies of HeaderWordStore.normal")

    # Rename the independent archived module in a separate import namespace. The kernel checks
    # definitional equality of the entire curried propositions without using its native proof.
    archive_renamed = archived.replace("HeaderWordStore", "ArchivedHeaderWordStore")
    ref = compile_module(out, "ArchivedHeaderWordStore", archive_renamed, paths)
    compare = """import HeaderWordStore
import ArchivedHeaderWordStore
open Lean in
run_cmd do
  let env ← getEnv
  let some (.thmInfo original) := env.find? `ArchivedHeaderWordStore.normal | throwError "missing archive"
  let some (.thmInfo replacement) := env.find? `HeaderWordStore.normal | throwError "missing replacement"
  let same ← Elab.Command.liftTermElabM <| Meta.isDefEq original.type replacement.type
  unless same do throwError "the word-store theorem changed type"
example (cap val j : BitVec 64) (old : BitVec 8) :
    HeaderWordStore.run cap val j old = ArchivedHeaderWordStore.run cap val j old := rfl
"""
    compared = compile_module(out, "HeaderWordStoreInterface", compare, paths)

    # Change the source register of the physical 64-bit store. On the fitted path the
    # corrupted program stores its index (23) instead of the caller's word (165).
    index, = (i for i, f in enumerate(core["fns"]) if f["name"] == {"module": "frame", "name": "write_word"})
    pc, code = image.core_entries(core)[index]
    original, changed = 0xF8216902, 0xF8216901
    ops = words(code)
    require(ops.count(original) == 1, "original full-width store missing or ambiguous")
    at = pc + 4 * ops.index(original)
    file_offset = image.text.offset + at - image.text.addr
    mutant = bytearray(image.data)
    require(int.from_bytes(mutant[file_offset:file_offset + 4], "little") == original, "bad store file offset")
    struct.pack_into("<I", mutant, file_offset, changed)
    mutant_path = out / "changed-store.macho"
    mutant_path.write_bytes(mutant)
    mutated = word_projection(Image(mutant_path), core)
    require(mutated != archived, "changed ARM64 store did not change the projection")
    control = (mutated.partition("theorem normal")[0].replace("HeaderWordStore", "ChangedHeaderWordStore")
               + """theorem counterexample :
    (run 40 165 23 0).1 = true ∧ (run 40 165 23 0).2 = 23 ∧ (run 40 165 23 0).2 ≠ 165 := by decide
end ChangedHeaderWordStore
#print axioms ChangedHeaderWordStore.counterexample
""")
    control_source = compile_module(out, "ChangedHeaderWordStore", control, paths)
    boundaries = """import HeaderWordStore
namespace HeaderWordStore
theorem fittedBoundary : (run 40 0x1020304050607080 23 37).2 = 128
    ∧ (run 40 0x1020304050607080 30 37).2 = 16
    ∧ (run 40 0x1020304050607080 22 37).2 = 37
    ∧ (run 40 0x1020304050607080 31 37).2 = 37 := by decide
end HeaderWordStore
"""
    boundaries_sha = compile_module(out, "HeaderWordStoreBoundaries", boundaries, paths)
    result = {
        "image_sha256": sha(image.data), "core_sha256": sha(core_bytes), "signed": receipt["signed"],
        "theorem": THEOREM, "fixed_offset": 23, "bytes": 8, "capacity_lower_bound": 40,
        "archived_source_sha256": ARCHIVED_SOURCE, "source_sha256": checked,
        "olean_sha256": sha((out / "HeaderWordStore.olean").read_bytes()),
        "axioms": ["propext", "Quot.sound"], "native_reflection_axioms": 0,
        "interface_comparison_sha256": compared, "archived_module_comparison_sha256": ref,
        "boundaries_sha256": boundaries_sha, "word_function_sha256": sha(code),
        "mutation": {"pc": at, "original": original, "changed": changed, "image_sha256": sha(mutant),
                     "counterexample_source_sha256": control_source, "actual": 23, "expected": 165},
    }
    write_json(out / "fixed-header-word.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("image", "core", "archive", "prepared_receipt", "out"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    check(args.image, args.core, args.archive, args.prepared_receipt, args.out)
