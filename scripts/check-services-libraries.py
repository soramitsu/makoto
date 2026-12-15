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
from libraries.studies.qualification import isolated_env, qualify_export, reject_zero_weights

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
}
# These dependencies keep the 0.1 API, manifest and proof interpretation.
LEGACY = {
    "sha1", "base64", "num_bigint", "simdutf8", "arrayvec", "ctr", "ed25519", "subtle", "itoa",
    "hex", "http", "chacha20", "sm4",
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
}
# Pure libraries must stay pure even if a policy file is added to a patch.
CAPABILITIES = {
    "getrandom": ["rand"],
    "tempfile": ["fs"],
    "iroha_observer_store": ["fs"],
    "iroha_config_base": ["fs"],
    "tungstenite": ["net", "rand", "time"],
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
    report = qualify_export(tool, package, env, goals=goals, cases=cases,
                            profile="makoto-linear/3" if name in LEGACY else "makoto-linear/4",
                            capabilities=CAPABILITIES.get(name, []), native=native, sanitize=sanitize)
    if name == "itoa":
        check_decimal(tool, package, env, report)
    if name == "num_bigint":
        check_wide_slices(tool, package, env, report)
    if name in BOUNDS_CONTROLS:
        reject_zero_weights(tool, package, env, BOUNDS_CONTROLS[name])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, default=ROOT / "target/release/kamotsu")
    parser.add_argument("--package", choices=CASES, help="check a single pinned export")
    parser.add_argument("--native", action="store_true", help="also compare checked native cases")
    parser.add_argument("--sanitize", action="store_true", help="also compare ASan and TSan on Apple ARM64")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-host-libs-") as tmp:
        work = Path(tmp).resolve()
        tool = work / "kamotsu"
        shutil.copy2(args.kamotsu, tool)
        tool.chmod(0o555)
        names = [args.package] if args.package else CASES
        for name in names:
            qualify(tool, work, name, args.native or args.sanitize, args.sanitize)


if __name__ == "__main__":
    main()
