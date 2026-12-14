"""Check the RS16 implementation and public examples separately from the linked trial."""
import argparse
import json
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
from libraries.studies.configuration.controls import edit, outcomes
from libraries.studies.qualification import isolated_env, qualify_export, require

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


def controls(program, package, env):
    path = package / "src/rs16.mkt"
    original = path.read_text(encoding="utf-8")
    report = json.loads((package.parent / "coverage.json").read_bytes())
    for item, before, after, steps in [
        ("table_start", "result <= 16320", "result <= 16319", (3,)),
        ("scale_wide", "lower > usize::MAX - upper", "lower >= usize::MAX - upper", (21,)),
        ("shape", "let stripes = earlier + 1;", "let stripes = earlier + 0;", (74, 84)),
        ("row_start", "if size > limit - start", "if size > limit - base", (22,)),
    ]:
        prefix = "rs16::" + item
        ids = [o["id"] for o in report["obligations"] if o["id"].startswith(prefix + "#")]
        expected = [f"{prefix}#s{step}.postcondition.1" for step in steps]
        with tempfile.TemporaryDirectory(dir=package.parent) as tmp:
            trial = Path(tmp) / package.name
            shutil.copytree(package, trial, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
            (trial / "src/rs16.mkt").write_text(edit(original, item, before, after), encoding="utf-8")
            proc = subprocess.run([program, "--message-format", "json", "prove",
                                   "--native-proofs", "--item", prefix],
                                  cwd=trial, capture_output=True, text=True, env=env)
            rows = [json.loads(line) for line in proc.stdout.splitlines() if line]
            require(outcomes(rows, proc.returncode, expected) == ids,
                    f"Changed inventory after editing {prefix}")
            print(f"Changing {before!r} reopened {', '.join(expected)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    binaries = LIBRARIES.parent / "target/release"
    parser.add_argument("--kamotsu", type=Path, default=binaries / "kamotsu")
    parser.add_argument("--makotoc", type=Path, default=binaries / "makotoc")
    parser.add_argument("--sanitize", action="store_true", help="also run ASan and TSan on Apple ARM64")
    parser.add_argument("--controls", action="store_true", help="check false contracts and implementations")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-rs16-") as tmp:
        work = Path(tmp).resolve()
        tool, compiler = work / "kamotsu", work / "makotoc"
        for binary, copy in ((args.kamotsu, tool), (args.makotoc, compiler)):
            shutil.copy2(binary, copy)
            copy.chmod(0o555)
        env = isolated_env(work)
        pins = checkout.load_sources(LIBRARIES)
        patches = checkout.release_patches(HERE.parent, pins)
        name = "iroha_primitives"
        checkout.export_package(LIBRARIES, work, name, pins[name], patches[name])
        package = work / "rs16_trial"
        extract(work / name, package)
        qualify_export(tool, package, env, goals=486, cases=14, profile="makoto-linear/4",
                       capabilities=[], native=True, sanitize=args.sanitize)
        module = work / "module.json"
        with module.open("wb") as stream:
            subprocess.run([compiler, "emit-c", "--library-json", package], stdout=stream,
                           check=True, cwd=work, env=env)
        subprocess.run([sys.executable, "-B", HERE / "compare.py", "--module", module,
                        "--vectors", work / name / "conformance/rs16_vectors.txt"], check=True)
        if args.controls:
            controls(tool, package, env)


if __name__ == "__main__":
    main()
