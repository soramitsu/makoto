"""Execute all numeric, quantity and RS16 tests in a copied host trial."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LIBRARIES = HERE.parents[1]
sys.path.insert(0, str(LIBRARIES.parent))
from libraries import checkout
from libraries.studies.qualification import isolated_env, require
from report import inventory

MANIFEST = """[package]
name = "primitive_probe"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[dependencies]
iroha_primitives = { path = "../iroha_primitives" }

[capabilities]
time = true
"""

TESTS = {
    "rs16": {
        "reject_invalid_geometry": 1,
        "reject_inconsistent_codeword_or_padding": 5,
        "terminal_geometry_and_field_polynomial": 3,
        "rust_codeword_columns": 2,
        "selected_parity_and_systematic_columns_recover_the_rust_codeword": 3,
        "packed_four_two_recovers_and_checks_a_supplied_target": 3,
    },
    "numeric_frame": {
        "nominal_types_and_negative_decimal_canonicality": 4,
        "signed_and_unsigned_words_round_trip_at_the_scalar_limits": 4,
    },
    "quantity": {
        "compare_works_when_a_difference_would_not_fit": 1,
        "products_normalize_before_narrowing": 3,
        "strict_signed_mantissa_and_scale": 4,
        "decimal_text_is_canonical_and_output_is_atomic": 7,
        "exact_arithmetic_normalizes_before_narrowing": 5,
        "bare_monetary_wire_for_zero_and_signed_mantissa_boundary": 2,
    },
}
TEST = re.compile(r"^#\[test\]\nfn (\w+)\(\) \{(.*?)^}\n", re.M | re.S)
ASSERTION = re.compile(r"^( +)assert (.*?);$", re.M | re.S)
# In numeric_frame, a by-block decomposes an assertion into proof-only
# steps. Retain its complete outer expression for the executable probe.
FRAME_HINT = re.compile(r" by \{\n(?:        assert [^;\n]+;\n)+    \}(?=;)")
# The decimal test establishes the parsed amount and the rendered bytes in
# two proof blocks. Its original assertions immediately follow those proofs.
DECIMAL_HINT = re.compile(r"^    proof \{\n(?:        [^\n]+;\n)+    \}\n(?=    assert )", re.M)
DEPENDENCIES = ("iroha_primitives", "norito", "sha2", "simdutf8", "num_bigint")


# Hash the complete five-package closure before changing any tests.
TREE = "sha256:3632c2b0aee7c21d67db69aac1d30629f585c6813d9aee0f8416f4e5b54ba281"
# These changed expectations must each cause a separate invocation to return false.
CONTROLS = {
    "terminal_geometry_and_field_polynomial": ("doubled == 0x100b", "doubled == 0x100a"),
    "nominal_types_and_negative_decimal_canonicality": ("first == Some(46)", "first == Some(45)"),
    "bare_monetary_wire_for_zero_and_signed_mantissa_boundary": ("bytes[5] == 128", "bytes[5] == 129"),
}


def prepare(source, work):
    for name in DEPENDENCIES:
        shutil.copytree(source / name, work / name, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
    require(inventory(work)[2] == TREE, "Review the primitives source inventory")
    original, controls = [], []
    for module, cases in TESTS.items():
        src = work / "iroha_primitives/src"
        path = src / (module + ".mkt")
        spec = src / (module + ".spec.mkt")
        text = path.read_text()
        if text.count("#[test]") != len(cases) or [t[0] for t in TEST.findall(text)] != list(cases):
            raise ValueError(f"Review the {module} test inventory")
        contracts = spec.read_text()
        branch = []
        altered = []

        def test(match):
            name, body = match.groups()
            if module == "numeric_frame":
                body, hints = FRAME_HINT.subn("", body)
                expected = 1 if name == "nominal_types_and_negative_decimal_canonicality" else 2
                require(hints == expected, f"Review proof hints in {name}")
            if module == "quantity" and name == "decimal_text_is_canonical_and_output_is_atomic":
                body, hints = DECIMAL_HINT.subn("", body)
                require(hints == 2, f"Review proof hints in {name}")
            if len(ASSERTION.findall(body)) != cases[name]:
                raise ValueError(f"Review the assertion inventory in {module}::{name}")
            # A missing shape, plan or quantity in these seven match arms
            # was an unconditional assertion failure followed by a void return.
            body = body.replace("assert false;\n            return;", "return false;")
            body = ASSERTION.sub(r"\1if !(\2) { return false; }", body)
            if "assert " in body or "return;" in body:
                raise ValueError(f"Unconverted assertion or return in {name}")
            signature = f"fn {name}() -> bool"
            branch.append(name)
            original.append((module, name, len(branch)))
            if name in CONTROLS:
                before, after = CONTROLS[name]
                require(body.count(before) == 1, f"Review changed expectation for {name}")
                control = f"fn altered_{name}() -> bool"
                branch.append(f"altered_{name}")
                controls.append((module, f"altered_{name}", len(branch)))
                altered.append(f"{control} {{{body.replace(before, after)}    true\n}}\n")
            return f"{signature} {{{body}    true\n}}\n"

        converted = TEST.sub(test, text)
        signature = "pub fn run_case(index: usize) -> bool"
        choices = [f"    if index == {i} {{ return {name}(); }}" for i, name in enumerate(branch, 1)]
        dispatch = signature + " {\n" + "\n".join(choices) + "\n    false\n}\n"
        path.write_text(converted + "\n" + "\n".join(altered) + "\n" + dispatch)
        spec.write_text(contracts + f"""
{signature}
    ensures result ==> 1 <= index <= {len(branch)};
example run_case(0) == false;
example run_case({len(branch)+1}) != true;
""")
    require(len(controls) == len(CONTROLS), "Missing runtime controls")
    root = work / "primitive_probe"
    (root / "src").mkdir(parents=True)
    (root / "Kamotsu.toml").write_text(MANIFEST)
    calls = dict(enumerate(original + controls, 1))
    checks = []
    for i, (module, _, index) in calls.items():
        failure = f"!passed{i}" if i <= len(original) else f"passed{i}"
        checks.append(f"    let passed{i} = {module}::run_case({index});\n    if {failure} {{ return {i}; }}")
    main = "fn main() -> u8 uses time {\n    let now = os_steady_ms();\n" + "\n".join(checks) + "\n    0\n}\n"
    (root / "src/main.mkt").write_text(main)
    return root, {i: f"{module}::{name}" for i, (module, name, _) in calls.items()}


def run(tool, work, source):
    env = isolated_env(work)
    env.setdefault("KAMOTSU_JOBS", "2")
    package, calls = prepare(source, work)
    subprocess.run([tool, "build"], cwd=package, env=env, check=True)
    program = package / "target/debug/primitive_probe"
    code = subprocess.run([program], cwd=package, env=env).returncode
    if code:
        raise RuntimeError(f"Runtime check failed in {calls.get(code, 'process')} (exit {code})")
    print(f"All {len(calls) - len(CONTROLS)} original test bodies passed "
          f"({sum(sum(t.values()) for t in TESTS.values())} assertion sites). "
          f"Rejected {len(CONTROLS)} changed expectations.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, nargs="?",
                        help="use a complete host export instead of the five pinned Git checkouts")
    parser.add_argument("--kamotsu", type=Path, default=LIBRARIES.parent / "target/makoto/bin/kamotsu")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-primitives-") as tmp:
        work = Path(tmp).resolve()
        if args.source:
            source = args.source.resolve()
        else:
            source = work / "pinned"
            pins = checkout.load_export_sources(LIBRARIES)
            catalog = checkout.release_patches(LIBRARIES, pins)
            trial = checkout.release_patches(HERE, pins)
            require(not catalog.keys() & trial.keys(), "Trial replaces an existing catalog patch")
            names = checkout.export_release(LIBRARIES, pins, catalog | trial, "iroha_primitives", source)
            require(names == sorted(DEPENDENCIES), "Review the primitives dependencies")
        run(args.kamotsu.resolve(), work, source)


if __name__ == "__main__":
    main()
