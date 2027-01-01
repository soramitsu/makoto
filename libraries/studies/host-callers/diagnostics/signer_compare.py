"""Check compiled signer functions and optional certificate projections against C oracles."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parents[3]
sys.path[:0] = [str(WORKSPACE), str(HERE.parent)]
from libraries import checkout
from libraries.studies.qualification import (isolated_env, private_compiler, qualify_export,
                                             reject_zero_weights, require)
from report import inventory


TREE = "sha256:b3acd544d4046dcbabc869e720f77460e8821c8b5d1cb263abf6fedc4971aa18"
CERTIFICATE_TREE = "sha256:8813176c30f15f964efc6744631ca278b02106ddced52d38ca87856bcab15736"
MANIFEST = """[package]
name = "iroha_sumeragi"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["sumeragi"]
"""


def section(text, start, stop):
    require(text.count(start) == text.count(stop) == 1, f"Review signer section {start!r} to {stop!r}")
    left, right = text.index(start), text.index(stop)
    require(left < right, f"Reordered signer section {start!r}")
    return text[left:right]


def prepare(trial, work, *, certificates=False):
    """Extract signer functions, optionally including QC and timeout checks."""
    name = "iroha_sumeragi"
    if trial is None:
        libraries = WORKSPACE / "libraries"
        pins = checkout.load_export_sources(libraries)
        overlays = checkout.release_patches(HERE.parent, pins, services=True)
        trial = work / "pinned"
        trial.mkdir()
        checkout.export_package(libraries, trial, name, pins[name], overlays[name])
    source = trial / name / "src"
    body = (source / "sumeragi.mkt").read_text()
    spec = (source / "sumeragi.spec.mkt").read_text()
    if certificates:
        # Keep both certificate projections, including their actual types,
        # helper lemma, context constructor and unmodified test procedures.
        # No roster parser or fabricated authority constructor is exported.
        methods = (body[:body.index("fn precedes")]
                   + section(body, "pub fn signer_bit", "pub fn global_authority_prefix")
                   + section(body, "pub fn exact_signers(", "#[test]\nfn canonical_keys_and_production_width")
                   + section(body, "#[test]\nfn bitmap_width_spare_bits", "#[test]\nfn bounded_roster_and_bitmap"))
        contracts = (spec[:spec.index("/// Check the canonical")]
                     + section(spec, "// After scanning", "/// Check a canonical global roster")
                     + section(spec, "/// Enforce the same", "example seats(SAMPLE_FOUR) ==")
                     + spec[spec.index("example exact_signers(4, [7])"):])
        require(methods.count("pub fn ") == contracts.count("pub fn ") == 8
                and methods.count("#[test]") == 5 and contracts.count("example ") == 16,
                "Review the extracted certificate functions and cases")
    else:
        methods = (body[:body.index("fn precedes")]
                   + section(body, "pub fn signer_bit", "pub fn global_authority_prefix")
                   + section(body, "pub fn exact_signers(", "pub fn qc_shape")
                   + section(body, "#[test]\nfn committee_arithmetic_and_global_policy", "fn test_context"))
        contracts = (section(spec, "/// Core arithmetic", "/// Check the canonical")
                     + section(spec, "// After scanning", "/// Check context")
                     + section(spec, "/// Enforce the same", "const SAMPLE_CONTEXT")
                     + section(spec, "example fault_threshold(31)", "example seats(SAMPLE_FOUR) ==")
                     + section(spec, "example exact_signers(4, [7])", "example qc_shape(SAMPLE_FOUR, SAMPLE_COMMIT, [7], [0u8; 96])"))
        require(methods.count("pub fn ") == contracts.count("pub fn ") == 6
                and methods.count("#[test]") == 1 and contracts.count("example ") == 12,
                "Review the extracted committee functions and cases")
    package = work / name
    (package / "src").mkdir(parents=True)
    (package / "Kamotsu.toml").write_text(MANIFEST)
    (package / "src/sumeragi.mkt").write_text(methods)
    (package / "src/sumeragi.spec.mkt").write_text(contracts)
    if certificates:
        shutil.copyfile(source / "sumeragi.proof.mkt", package / "src/sumeragi.proof.mkt")
    expected = CERTIFICATE_TREE if certificates else TREE
    actual = inventory(work)[2]
    require(actual == expected, f"Review the extracted signer source inventory {actual}")
    return package


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, nargs="?",
                        help="use a complete client or peer export instead of the pinned committee checkout")
    parser.add_argument("--makotoc", type=Path, default=WORKSPACE / "target/makoto/bin/makotoc")
    parser.add_argument("--kamotsu", type=Path,
                        help="also check, build, independently verify and repeat the isolated locked release")
    parser.add_argument("--certificates", action="store_true",
                        help="include QC and timeout validators in the extracted package and release")
    parser.add_argument("--sanitize", action="store_true", help="include native, ASan and TSan on Apple ARM64")
    args = parser.parse_args()
    if args.sanitize and not args.kamotsu:
        parser.error("--sanitize requires --kamotsu")
    trial = args.export.resolve() if args.export else None
    if trial is not None:
        name, _, tree = inventory(trial)
        require(name in ("iroha", "iroha_p2p"), "Expected a linked client or peer trial")
        print(f"Source tree {tree}", flush=True)
    with tempfile.TemporaryDirectory(prefix="makoto-signers-") as tmp:
        work = Path(tmp).resolve()
        package = prepare(trial, work, certificates=args.certificates)
        print(f"Isolated signer tree {CERTIFICATE_TREE if args.certificates else TREE}", flush=True)
        env = isolated_env(work)
        emitted = subprocess.run([args.makotoc.resolve(), "emit-c", "--library-json", package],
                                 cwd=work, env=env, stdout=subprocess.PIPE, check=True)
        (work / "emit.c").write_text(json.loads(emitted.stdout)["source"])
        drivers = ["signer_compare.c"]
        if args.certificates:
            drivers.append("certificate_compare.c")
        for driver in drivers:
            shutil.copyfile(HERE / driver, work / driver)
            subprocess.run(["cc", "-std=c11", "-O2", driver, "-o", "compare"], cwd=work, check=True)
            subprocess.run([work / "compare"], cwd=work, check=True)
        if args.kamotsu:
            tool = private_compiler(args.kamotsu, work)
            qualify_export(tool, package, env, goals=328 if args.certificates else 148,
                           cases=21 if args.certificates else 13, profile="makoto-linear/4",
                           capabilities=[], native=args.sanitize, sanitize=args.sanitize)
            reject_zero_weights(tool, package, env, "sumeragi::exact_signers_prefix#s35.bounds.1")


if __name__ == "__main__":
    main()
