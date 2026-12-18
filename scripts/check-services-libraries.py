#!/usr/bin/env python3
"""Check the services libraries and their compatibility dependencies in unreviewed local releases."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from libraries.conformance.itoa.check import check_decimal
from libraries.conformance.num_bigint.check import check_wide_slices
from libraries.studies.configuration import check as configuration
from libraries.studies.qualification import check_source_edits, isolated_env, qualify_export, reject_zero_weights

HOST = ROOT / "libraries/studies/host-callers"
# Pin tests and examples separately across the complete linked program.
LINKED = {
    "iroha": (22227, 222, 843),
    "iroha_config": (12559, 98, 348),
    "iroha_p2p": (26303, 244, 891),
}
WORLDS = {
    "getrandom": "conformance/world.json",
    "tungstenite": "conformance/world.json",
    "iroha": "../getrandom/conformance/world.json",
    "iroha_p2p": "../getrandom/conformance/world.json",
}

# Expected obligations and executed cases. Pin both so a dropped example or
# an empty native run cannot look like a successful migration.
CASES = {
    "zeroize": (9, 3),
    "getrandom": (100, 12),
    "tempfile": (136, 11),
    "iroha_observer_store": (919, 53),
    "tungstenite": (1608, 46),
    "toml": (5405, 227),
    "iroha_config_base": (6674, 250),
    "sha1": (290, 10),
    "base64": (334, 9),
    "num_bigint": (531, 23),
    "simdutf8": (305, 6),
    "arrayvec": (96, 14),
    "ctr": (71, 2),
    "ed25519": (97, 10),
    "subtle": (66, 14),
    "itoa": (420, 10),
    "hex": (226, 7),
    "http": (189, 14),
    "chacha20": (322, 8),
    "sm4": (284, 6),
    "sm3": (345, 11),
    "keccak": (210, 5),
    **{name: (goals, tests + examples) for name, (goals, tests, examples) in LINKED.items()},
}
# These dependencies keep the 0.1 API, manifest and proof interpretation.
LEGACY = {
    "sha1", "base64", "num_bigint", "simdutf8", "arrayvec", "ctr", "ed25519", "subtle", "itoa",
    "hex", "http", "chacha20", "sm4", "sm3", "keccak",
}
BOUNDS_CONTROLS = {
    "arrayvec": "arrayvec::try_extend_from_slice#s36.bounds.1",
    "ctr": "ctr32_be::block_at#s24.bounds.1",
    "ed25519": "ed25519::split#s6.bounds.1",
    "subtle": "subtle::equal_range#s28.bounds.1",
    "itoa": "itoa::unsigned#s16.bounds.1",
    "hex": "hex::decode#s24.bounds.1",
    "http": "http_field::normalize_name#s23.bounds.1",
    "chacha20": "chacha20::xor_prefix#s39.bounds.1",
    "sm4": "sm4_block::schedule#s37.bounds.1",
    "sm3": "sm3::update_range#s33.bounds.1",
    "keccak": "keccak::p1600#s12.bounds.1",
}
# These edits preserve the item's obligation IDs and classes. They must
# fail because of the altered bytes, positions or acceptance decisions.
SOURCE_CONTROLS = {
    "subtle": [
        ("subtle", "byte_equal", "nonzero ^ 1", "nonzero ^ 0", "s6.postcondition.1"),
        ("subtle", "equal_range", "difference |=", "difference ^=", "s24.invariant_preserved.2"),
    ],
    "hex": [
        ("hex", "decode", "16 * hi + lo", "16 * lo + hi", "s20.invariant_preserved.2"),
        ("hex", "decode", "offset: at + 1", "offset: at + 0", "s45.postcondition.1"),
    ],
    "http": [
        ("http_field", "fold", "b + 32", "b + 31", "s8.postcondition.1"),
        ("http_field", "value", "b == 127", "b == 126", "s15.invariant_preserved.2", "s30.postcondition.1"),
        ("http_status", "read", "a < 49", "a < 48", "s57.postcondition.1", "s57.postcondition.2"),
    ],
    "chacha20": [
        ("chacha20", "permute", "rol(d ^ a, 16)", "rol(d ^ a, 15)", "s2.invariant_preserved.2"),
        ("chacha20", "hchacha", "s[i + 8 * (i / 4)]", "s[i + 7 * (i / 4)]", "s17.invariant_preserved.2"),
    ],
    "sm4": [
        ("sm4_block", "schedule", "keys[i] = w[i + 4];", "keys[i] = w[i + 3];", "s50.invariant_preserved.2"),
        ("sm4_block", "decrypt", "true", "false", "s1.postcondition.1"),
    ],
    "sm3": [
        ("sm3", "round_t", "0x79cc4519u32", "0x79cc4518u32", "s12.postcondition.1"),
        ("sm3", "update_range", "ctx.bytes = total;", "ctx.bytes = n;", "s49.postcondition.2", "s49.postcondition.4"),
        ("sm3", "finalize", "used >= 56", "used > 56", "s37.postcondition.1"),
    ],
    "keccak": [
        ("keccak", "round", "2 * column + 3 * row", "2 * column + 2 * row", "s30.invariant_preserved.2"),
        ("keccak", "round", "state[0] ^ rc", "state[0] ^ 0", "s164.postcondition.1"),
        ("keccak", "f1600", "p1600(&mut state, 24)", "p1600(&mut state, 23)", "s3.postcondition.1"),
    ],
}
# Pure libraries must stay pure even if a policy file is added to a patch.
CAPABILITIES = {
    "getrandom": ["rand"],
    "tempfile": ["fs"],
    "iroha_observer_store": ["fs"],
    "iroha_config_base": ["fs"],
    "tungstenite": ["net", "rand", "time"],
    "iroha": ["alloc", "net", "rand", "time"],
    "iroha_config": ["alloc", "fs"],
    "iroha_p2p": ["alloc", "fs", "net", "rand", "time"],
}


def qualify(tool, work, name, native, sanitize):
    export = work / ("export-" + name)
    if name == configuration.ROOT:
        configuration.export(export)
    else:
        option = "--export-release" if name in LEGACY else "--export-services"
        subprocess.run([sys.executable, "-B", ROOT / "libraries/checkout.py", option,
                        name, export], check=True)
    package = export / name
    goals, cases = CASES[name]
    env = isolated_env(work)
    policy = counts = payload = None
    if name in LINKED:
        # Start each linked program cold. Reuse only its own checked witnesses
        # between commands. Coverage and independent verification run cache-free.
        env["KAMOTSU_EVIDENCE_CACHE"] = str(export / "witness-cache")
        policy = HOST / "diagnostics/client-policy.toml" if name == "iroha" else package / "Kotowari.toml"
        counts = LINKED[name][1:]
        # A candidate subject is a consistency check. It cannot authorize a release.
        payload = export / "candidate.json"
    report = qualify_export(tool, package, env, goals=goals, cases=cases,
                            profile="makoto-linear/3" if name in LEGACY else "makoto-linear/4",
                            capabilities=CAPABILITIES.get(name, []), native=native, sanitize=sanitize,
                            world=WORLDS.get(name), policy=policy, case_counts=counts, review_file=payload)
    if name in LINKED:
        subprocess.run([sys.executable, "-B", HOST / "contracts/receipt.py", export,
                        package / "target/release", package / "Kamotsu.lock", "--review", payload], check=True)
        if name in ("iroha", "iroha_config"):
            subprocess.run([sys.executable, "-B", HOST / "contracts/controls.py",
                            "--kamotsu", tool, package], check=True)
    if name in SOURCE_CONTROLS:
        check_source_edits(tool, package, env, report, SOURCE_CONTROLS[name])
    if name == "itoa":
        check_decimal(tool, package, env, report)
    if name == "num_bigint":
        check_wide_slices(tool, package, env, report)
    if name in BOUNDS_CONTROLS:
        reject_zero_weights(tool, package, env, BOUNDS_CONTROLS[name])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, default=ROOT / "target/release/kamotsu")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--package", choices=CASES, help="check a single pinned export")
    selection.add_argument("--standalone", action="store_true",
                           help="check the 22 smaller exports when running the three linked roots separately")
    parser.add_argument("--native", action="store_true", help="also compare checked native cases")
    parser.add_argument("--sanitize", action="store_true", help="also compare ASan and TSan on Apple ARM64")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-host-libs-") as tmp:
        work = Path(tmp).resolve()
        tool = work / "kamotsu"
        shutil.copy2(args.kamotsu, tool)
        tool.chmod(0o555)
        names = [args.package] if args.package else [n for n in CASES if not args.standalone or n not in LINKED]
        for name in names:
            qualify(tool, work, name, args.native or args.sanitize, args.sanitize)


if __name__ == "__main__":
    main()
