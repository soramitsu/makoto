"""Run all original BLS test conditions in a separate private binary."""
import re
import subprocess

TESTS = {
    "frobenius_squared_cycles_and_conjugates_the_quadratic_extension": 4,
    "basic_field_arithmetic": 2,
    "malformed_or_empty_verification": 1,
    "hash_to_curve_consumes_only_the_initialized_prefix": 2,
    "grouped_verification_refuses_inconsistent_extents_before_pairing": 1,
    "public_key_admission_refuses_infinity_and_uncompressed_inputs": 1,
    "empty_roster_and_malformed_keys_cannot_verify": 1,
}
TEST = re.compile(r"^#\[test\]\nfn (\w+)\(\) \{(.*?)^}\n", re.M | re.S)
OPEN = {
    "frobenius_squared_cycles_and_conjugates_the_quadratic_extension": (22, 28, 62, 63),
    "basic_field_arithmetic": (10, 19),
    "hash_to_curve_consumes_only_the_initialized_prefix": (13,),
}


def original_tests(source):
    if [t[0] for t in TEST.findall(source)] != list(TESTS) or source.count("#[test]") != len(TESTS):
        raise ValueError("Review the BLS test inventory")


def isolated(source):
    """Retain every definition and all four fully replayed upstream tests."""
    original_tests(source)
    return TEST.sub(lambda match: "" if match[1] in OPEN else match[0], source)


def run(tool, root, env):
    """Keep the tests as executable checks, without recording their truth as proved."""
    source = (root / "blst/src/bls_min_pk.mkt").read_text()
    original_tests(source)

    def check(match):
        name, body = match.groups()
        body, n = re.subn(r"^    assert (.*);$", r"    if !(\1) { return false; }", body, flags=re.M)
        if n != TESTS[name] or "assert " in body:
            raise ValueError(f"Review assertions in {name}")
        return f"fn {name}() -> bool {{{body}    true\n}}\n"

    spec = (root / "blst/src/bls_min_pk.spec.mkt").read_text()
    start = spec.index("#[derive(Copy)]\npub struct DecodedRoster {")
    roster = spec[start:spec.index("\n}", start) + 2].replace("pub struct ", "struct ")
    operations = TEST.sub(check, source).replace("pub fn ", "fn ")
    calls = [f"    let ok{i} = {name}();\n    if !ok{i} {{ return {i}; }}"
             for i, name in enumerate(TESTS, 1)]
    main = "fn main() -> u8 uses time {\n    let now = os_steady_ms();\n" + "\n".join(calls) + "\n    0\n}\n"
    package = root / "bls_probe"
    (package / "src").mkdir(parents=True)
    (package / "Kamotsu.toml").write_text("""[package]
name = "bls_probe"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[dependencies]
sha2 = { path = "../sha2" }
[capabilities]
time = true
""")
    (package / "src/main.mkt").write_text(roster + "\n" + operations + "\n" + main)
    subprocess.run([tool, "build"], cwd=package, env=env, check=True)
    code = subprocess.run([package / "target/debug/bls_probe"], cwd=package, env=env).returncode
    if code:
        test = list(TESTS)[code - 1] if 1 <= code <= len(TESTS) else "process"
        raise RuntimeError(f"BLS runtime check failed in {test} (exit {code})")
    print(f"All {len(TESTS)} BLS test bodies passed ({sum(TESTS.values())} runtime conditions)", flush=True)
