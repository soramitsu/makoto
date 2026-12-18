"""Run all BLAKE2 test expressions with private, contracted library definitions."""
from collections import Counter
import re
import subprocess

from libraries.studies.blake2_tests import TEST, original_tests

# Expected dynamic visits to each assertion in source order, including the
# conditional block-edge checks and the 11 range splits.
VISITS = {
    "output_width_and_block_boundaries": (1,) * 6,
    "invalid_digest_size_preserves_output": (1,),
    "bounded_digest": (1,),
    "streaming_block_edges_and_forks": (14, 385, 1),
    "full_stream_preserves_state": (1,),
    "personalized_512_digest_and_range_rollback": (1,),
    "streamed_512_crosses_a_full_block": (129, 1),
    "range_updates_match_byte_pushes_at_every_block_join_and_refuse_atomically": (385, 11, 1),
    "personalized_256_resumes_after_a_full_block": (1, 1, 1),
    "blake2s_block_and_finalization_boundaries": (1,) * 6,
}


def driver(source):
    text = original_tests((source / "src/blake2.mkt").read_text())
    spec = (source / "src/blake2.spec.mkt").read_text()
    signatures = re.findall(r"^pub fn .*?(?= \{$)", text, re.M)
    if (spec.count("#[derive(Copy)]\npub struct ") != 2
            or len(signatures) != spec.count("pub fn ") or len(signatures) != 13):
        raise ValueError("Review BLAKE2 public declarations")
    # Move the complete contract onto each private implementation. Keep the
    # constant tables, state types and spec functions used by those contracts.
    for signature in signatures:
        declaration = re.search(rf"^{re.escape(signature)}((?:\n    .+)+);$", spec, re.M)
        if not declaration or spec.count(signature) != 1:
            raise ValueError(f"Missing BLAKE2 signature {signature}")
        spec = spec.replace(declaration[0], "")
        text = text.replace(signature + " {", signature.removeprefix("pub ") + declaration[1] + "\n{")
    # The linked package runs the examples. A semicolon inside an array is
    # part of the expression, so only end a declaration at a line boundary.
    spec, examples = re.subn(r"^example .*?;$", "", spec, flags=re.M | re.S)
    if examples != 26 or "example " in spec:
        raise ValueError("Review BLAKE2 examples")
    spec = re.sub(r"^///.*\n", "", spec, flags=re.M)
    spec = spec.replace("pub struct ", "struct ").replace("pub spec fn ", "spec fn ")
    if [t[0] for t in TEST.findall(text)] != list(VISITS) or text.count("#[test]") != len(VISITS):
        raise ValueError("Review BLAKE2 test inventory")
    visits = {}

    def test(match):
        name, body = match.groups()
        index = 0

        def check(expr):
            nonlocal index
            site = len(visits) + 1
            visits[str(site)] = VISITS[name][index]
            index += 1
            return f"{expr[1]}if !({expr[2]}) {{ return false; }} print_uint({site}); println();"

        body = re.sub(r"^( +)assert (.*?);$", check, body, flags=re.M | re.S)
        if index != len(VISITS[name]) or "assert " in body:
            raise ValueError(f"Review assertions in {name}")
        return f"fn {name}() -> bool uses io {{{body}    true\n}}\n"

    operations = TEST.sub(test, text)
    calls = [f"    let ok{i} = {name}();\n    if !ok{i} {{ return {i}; }}" for i, name in enumerate(VISITS, 1)]
    main = "fn main() -> u8 uses io, time {\n    let now = os_steady_ms();\n" + "\n".join(calls) + "\n    0\n}\n"
    return spec + "\n" + operations + "\n" + main, visits


def run(tool, root, env, *, expected_failure=None):
    package = root / "blake2_probe"
    body, visits = driver(root / "blake2")
    (package / "src").mkdir(parents=True)
    (package / "Kamotsu.toml").write_text("""[package]
name = "blake2_probe"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[capabilities]
io = true
time = true
""")
    (package / "src/main.mkt").write_text(body)
    subprocess.run([tool, "build"], cwd=package, env=env, check=True)
    result = subprocess.run([package / "target/debug/blake2_probe"], cwd=package, env=env,
                            stdout=subprocess.PIPE, text=True)
    code = result.returncode
    if expected_failure is not None:
        if code != list(VISITS).index(expected_failure) + 1:
            raise RuntimeError(f"Expected {expected_failure} to detect the changed block boundary, got exit {code}")
        print(f"Changed block boundary failed in {expected_failure}", flush=True)
        return
    if code:
        test = list(VISITS)[code - 1] if 1 <= code <= len(VISITS) else "process"
        raise RuntimeError(f"BLAKE2 runtime check failed in {test} (exit {code})")
    if Counter(result.stdout.splitlines()) != visits:
        raise RuntimeError("Unexpected BLAKE2 assertion execution counts")
    print(f"All {len(VISITS)} BLAKE2 test bodies passed "
          f"({len(visits)} conditions, {sum(visits.values())} evaluations)", flush=True)
