"""Check the RS16 implementation and public examples separately from the linked trial."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LIBRARIES = HERE.parents[2]
sys.path.insert(0, str(LIBRARIES.parent))
from libraries import checkout
from libraries.studies.qualification import (
    check_source_edits, isolated_env, qualify_export, reject_zero_weights, require,
)

# The linked package retains these tests. Their assertions have a separate
# inventory and remain visible in each complete host coverage report.
TESTS = [
    "reject_invalid_geometry",
    "reject_inconsistent_codeword_or_padding",
    "terminal_geometry_and_field_polynomial",
    "rust_codeword_columns",
    "selected_parity_and_systematic_columns_recover_the_rust_codeword",
    "packed_four_two_recovers_and_checks_a_supplied_target",
]
TEST = re.compile(r"^#\[test\]\nfn ([a-z_0-9]+)\(\) \{.*?^}\n", re.M | re.S)


def extract(source, dest):
    text = (source / "src/rs16.mkt").read_text(encoding="utf-8")
    require(TEST.findall(text) == TESTS, "Review the RS16 test inventory")
    body = TEST.sub("", text)
    require("#[test]" not in body and body.count("pub fn ") == 7,
            "Review the RS16 implementation inventory")
    (dest / "src").mkdir(parents=True)
    shutil.copyfile(HERE / "Kamotsu.toml.in", dest / "Kamotsu.toml")
    shutil.copyfile(source / "src/rs16.spec.mkt", dest / "src/rs16.spec.mkt")
    (dest / "src/rs16.mkt").write_text(body, encoding="utf-8")


CONTROLS = [
    ("rs16", "table_start", "result <= 16320", "result <= 16319", "s3.postcondition.1"),
    ("rs16", "scale_wide", "lower > usize::MAX - upper", "lower >= usize::MAX - upper",
     "s21.postcondition.1"),
    ("rs16", "shape", "let stripes = earlier + 1;", "let stripes = earlier + 0;",
     "s74.postcondition.1", "s84.postcondition.1"),
    ("rs16", "valid_shape", "shape(s.payload, s.k, s.m, s.maximum_row)",
     "shape(s.payload, s.m, s.k, s.maximum_row)", "s8.postcondition.1"),
    ("rs16", "width", "{ s.terminal_row }", "{ s.maximum_row }", "s11.postcondition.1"),
    ("rs16", "chunk_range", "index >= s.chunks", "index > s.chunks",
     "s11.postcondition.1", "s11.postcondition.2"),
    ("rs16", "locate_chunk", "scale(first, s.maximum_row)", "scale(first, s.terminal_row)",
     "s17.postcondition.1", "s25.postcondition.1", "s30.postcondition.1"),
    ("rs16", "locate_chunk", "index % n", "index / n", "s25.postcondition.1", "s30.postcondition.1"),
    ("rs16", "row_start", "if size > limit - start", "if size >= limit - start", "s20.postcondition.1"),
    ("rs16", "row_start", "if size > limit - start", "if size > limit - base",
     "s22.postcondition.1", "s22.postcondition.2"),
    ("rs16", "double", "^ 0x100b", "^ 0x1009", "s8.postcondition.1"),
    ("rs16", "product", "sum ^= term;", "sum ^= a;", "s4.invariant_preserved.2"),
    ("rs16", "inverse", "let mut e = 65534u16", "let mut e = 65532u16", "s4.invariant_entry.2"),
    ("rs16", "prepare", "if status > 1 {", "if status > 2 {", "s3.invariant_preserved.2"),
    # Keep the negation so disabling the guard preserves every statement ID.
    ("rs16", "reconstruct", "if !ready {", "if !true {", "s55.assert.1"),
    ("rs16", "systematic", "data > 16", "data >= 16", "s15.postcondition.1"),
    ("rs16", "recovery", "if src != k", "if src <= k", "s75.postcondition.1", "s101.postcondition.1"),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    binaries = LIBRARIES.parent / "target/release"
    parser.add_argument("--kamotsu", type=Path, default=binaries / "kamotsu")
    parser.add_argument("--makotoc", type=Path, default=binaries / "makotoc")
    parser.add_argument("--sanitize", action="store_true", help="also run ASan and TSan on Apple ARM64")
    parser.add_argument("--controls", action="store_true", help="check false source edits and a changed witness")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-rs16-") as tmp:
        work = Path(tmp).resolve()
        tool, compiler = work / "kamotsu", work / "makotoc"
        for binary, copy in ((args.kamotsu, tool), (args.makotoc, compiler)):
            shutil.copy2(binary, copy)
            copy.chmod(0o555)
        env = isolated_env(work)
        pins = checkout.load_export_sources(LIBRARIES)
        patches = checkout.release_patches(HERE.parent, pins)
        name = "iroha_primitives"
        checkout.export_package(LIBRARIES, work, name, pins[name], patches[name])
        package = work / "rs16_trial"
        extract(work / name, package)
        coverage = qualify_export(tool, package, env, goals=600, cases=14, profile="makoto-linear/4",
                                  capabilities=[], native=True, sanitize=args.sanitize)
        module = work / "module.json"
        with module.open("wb") as stream:
            subprocess.run([compiler, "emit-c", "--library-json", package], stdout=stream,
                           check=True, cwd=work, env=env)
        subprocess.run([sys.executable, "-B", HERE / "compare.py", "--module", module,
                        "--vectors", work / name / "conformance/rs16_vectors.txt"], check=True)
        if args.controls:
            check_source_edits(tool, package, env, coverage, CONTROLS)
            reject_zero_weights(tool, package, env, "rs16::denominators#s23.bounds.1")


if __name__ == "__main__":
    main()
