"""Check the three host dependencies under wide slice bounds and run independent comparisons."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import bls_runtime

HERE = Path(__file__).resolve().parent
STUDY = HERE.parent
LIBRARIES = STUDY.parents[1]
sys.path.insert(0, str(LIBRARIES.parent))
sys.path.insert(0, str(STUDY))
from blake2 import adapter
from libraries import checkout
from libraries.studies.configuration.controls import edit, outcomes
from libraries.studies.qualification import isolated_env, qualify_export, require
from evidence import reject_zero_weights
from report import compare, read

# Original and revised inventories for the entire wide consumer, including sha2 for blst.
# Columns give (proved, total) before and after, then gained IDs and retired open IDs.
EXPECTED = {
    "blst": ((838, 898), (1035, 1042), 37, 16),
    "curve25519_dalek": ((222, 259), (983, 987), 10, 23),
    "blake2": ((462, 489), (1109, 1110), 18, 8),
}
OPEN = {
    "bls_min_pk": bls_runtime.OPEN,
    "edwards": {
        "point_group_and_small_order": (46,),
        "compressed_basepoint": (5,),
        "secret_scalar_operations_on_group_boundaries": (21,),
        "montgomery_field_encoding_and_zero_inverse": (11,),
    },
    "blake2": adapter.OPEN,
}
MODULE = {"blst": "bls_min_pk", "curve25519_dalek": "edwards", "blake2": "blake2"}


def linked(tool, work, env, name, pins, patches):
    checkout.export_release(LIBRARIES, pins, patches, name, work)
    package = work / "harness"
    (package / "src").mkdir(parents=True)
    (package / "Kamotsu.toml").write_text(f"""[package]
name = "harness"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[dependencies]
{name} = {{path="../{name}"}}

[capabilities]
time = true
""")
    (package / "src/main.mkt").write_text("fn main() uses time { let now = os_steady_ms(); }\n")
    path = work / "coverage.json"
    subprocess.run([tool, "proof-coverage", "--report", path], cwd=package, env=env, check=True)
    return read(path, "harness")


def check_linked(name, before, after):
    prior, current = [{k for k, v in rows.items() if not v["replayed"]} for rows in (before, after)]
    module = MODULE[name]
    expected = {f"{module}::{fn}#s{n}.assert.1" for fn, steps in OPEN[module].items() for n in steps}
    compare(before, after)
    require(current == expected and all(after[k]["class"] == "assert" for k in current),
            f"{name} unexpected difference in open goals {current ^ expected}")
    inventory = ((len(before) - len(prior), len(before)), (len(after) - len(current), len(after)),
                 len((prior & after.keys()) - current), len(prior - after.keys()))
    require(inventory == EXPECTED[name] and current <= prior,
            f"{name} unexpected inventory {inventory} or new open IDs")
    print(f"{name} wide consumer replayed {inventory[1][0]}/{inventory[1][1]}. "
          f"All {len(current)} remaining goals are test assertions.", flush=True)


def edwards_controls(tool, release, env, report):
    changes = [
        ("minus", "67108845u64", "67108844u64", ["s2.invariant_preserved.2"]),
        ("product", "(b[i] as u64) * 19", "(b[i] as u64) * 18", ["s5.invariant_preserved.2"]),
        ("field_boundaries", "wrapped == eighteen", "wrapped != eighteen", ["s33.assert.1"]),
        ("field_boundaries", "square == ONE", "square != ONE", ["s34.assert.1"]),
        ("canonical_y", "key[0] < 237", "key[0] < 238", ["s11.postcondition.1"]),
        ("below_order", "scalar[i] < order[i]", "scalar[i] > order[i]", ["s18.postcondition.1"]),
        ("y_limbs", "(value as u32) << shift", "(value as u32) << 0", ["s11.invariant_preserved.2"]),
        ("width", "{ 26 } else { 25 }", "{ 25 } else { 26 }",
         ["s5.postcondition.2", "s5.postcondition.3"]),
        ("encode_field", "out[bit / 8] = combined;", "out[bit / 8] = 128;",
         ["s10.invariant_preserved.1"]),
        ("canonical_encoding_and_scalar_bounds", "scalar[0] -= 1;", "scalar[0] -= 0;", ["s21.assert.1"]),
        ("shifted_words", "prior[0] <<% 1", "prior[0] <<% 2", ["s55.postcondition.1"]),
        ("difference_words", "d0 >> 63", "d0 >> 62", ["s72.postcondition.1"]),
        ("subtracted_words", "v[3] & mask", "v[4] & mask", ["s78.postcondition.1"]),
        ("product_term", "b[k - i] as u32", "a[k - i] as u32", ["s16.postcondition.2"]),
        ("fold_low", "237 * fold", "236 * fold", ["s4.postcondition.2"]),
        ("fold_flag", "/ 7778", "/ 7779", ["s14.postcondition.2"]),
        ("full_width_reduction", "let wide = [255u8; 64]", "let wide = [254u8; 64]", ["s4.assert.1"]),
    ]
    source_controls(tool, release, env, report, "curve25519_dalek", ["harness", "curve25519_dalek"], changes)


def bls_controls(tool, release, env, report):
    changes = [
        ("multiply_digit", "(carry as u64)", "(digit as u64)", "s7.postcondition.1"),
        ("decompress_key", "(bytes[at] & 192) != 128", "(bytes[at] & 128) != 128", "s50.postcondition.1"),
        ("decompress_signature", "(bytes[0] & 192) != 128", "(bytes[0] & 128) != 128", "s64.postcondition.1"),
        ("push_key", "roster.count = n + 1", "roster.count = n + 0", "s51.postcondition.2"),
        ("verify_groups", "groups != digest_bytes / 32", "groups > digest_bytes / 32", "s131.postcondition.1"),
        ("decoded_point", "a >= BASE || b >= BASE", "a > BASE || b >= BASE", "s20.overflow.1"),
    ]
    ids = [row["id"] for row in report["obligations"]]
    source_controls(tool, release, env, ids, "blst", ["blst", "sha2"],
                    [(fn, old, new, [suffix]) for fn, old, new, suffix in changes])


def source_controls(tool, release, env, ids, library, packages, changes):
    """Make each edit separately and prove the original item in the same consumer."""
    for item, before, after, suffixes in changes:
        with tempfile.TemporaryDirectory(dir=release.parent) as tmp:
            trial = Path(tmp)
            for name in packages:
                shutil.copytree(release / name, trial / name,
                                ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
            module = MODULE[library]
            prefix = module + "::" + item
            path = trial / library / "src" / f"{module}.mkt"
            path.write_text(edit(path.read_text(), item, before, after))
            proc = subprocess.run([tool, "--message-format", "json", "prove",
                                   "--native-proofs", "--item", prefix],
                                  cwd=trial / packages[0], env=env, capture_output=True, text=True)
            rows = [json.loads(line) for line in proc.stdout.splitlines() if line]
            expected = [prefix + "#" + suffix for suffix in suffixes]
            original = [key for key in ids if key.startswith(prefix + "#")]
            require(outcomes(rows, proc.returncode, expected) == original,
                    f"Changed obligation inventory after editing {item}")
            print(f"Changing {before!r} reopened {', '.join(expected)}", flush=True)


def qualify_bls(tool, compiler, work, env, args):
    bls_runtime.run(tool, work / "trial", env)
    release = work / "isolated"
    for name in ("blst", "sha2"):
        shutil.copytree(work / "trial" / name, release / name,
                        ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
    package = release / "blst"
    path = package / "src/bls_min_pk.mkt"
    path.write_text(bls_runtime.isolated(path.read_text()))
    # Four tests and 16 examples in this library, plus 28 SHA-2 dependency cases.
    report = qualify_export(tool, package, env, goals=1030, cases=48, profile="makoto-linear/3",
                            capabilities=[], native=True, sanitize=args.sanitize)
    if args.controls:
        bls_controls(tool, release, env, report)
    module = work / "module.json"
    with module.open("wb") as stream:
        subprocess.run([compiler, "emit-c", "--library-json", package], stdout=stream,
                       check=True, cwd=work, env=env)
    subprocess.run([sys.executable, "-B", HERE / "blst/check.py", "--library-json", module,
                    "--core", package / "target/release/blst"], check=True, env=env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    binaries = LIBRARIES.parent / "target/release"
    parser.add_argument("--kamotsu", type=Path, default=binaries / "kamotsu")
    parser.add_argument("--makotoc", type=Path, default=binaries / "makotoc")
    parser.add_argument("--package", choices=EXPECTED, help="check just one dependency")
    parser.add_argument("--reference", type=Path, help="optional Rust curve-reference binary")
    parser.add_argument("--sanitize", action="store_true", help="also run ASan and TSan on Apple ARM64")
    parser.add_argument("--controls", action="store_true", help="check false edits and corrupt evidence")
    args = parser.parse_args()
    pins = checkout.load_export_sources(LIBRARIES)
    catalog = checkout.release_patches(LIBRARIES, pins)
    trial = checkout.release_patches(STUDY, pins)
    require(not catalog.keys() & trial.keys(), "A trial would replace a catalog patch")
    with tempfile.TemporaryDirectory(prefix="makoto-fields-") as tmp:
        root = Path(tmp).resolve()
        tool, compiler = root / "kamotsu", root / "makotoc"
        for binary, copy in ((args.kamotsu, tool), (args.makotoc, compiler)):
            shutil.copy2(binary, copy)
            copy.chmod(0o555)
        env = isolated_env(root)
        env.setdefault("KAMOTSU_JOBS", "3")
        for name in ([args.package] if args.package else EXPECTED):
            work = root / name
            work.mkdir()
            before = linked(tool, work / "prior", env, name, pins, catalog)
            after = linked(tool, work / "trial", env, name, pins, catalog | trial)
            check_linked(name, before, after)
            if name == "blst":
                qualify_bls(tool, compiler, work, env, args)
            elif name == "blake2":
                adapter.run(tool, compiler, work, env, args, before, after)
            else:
                if args.controls:
                    edwards_controls(tool, work / "trial", env, after)
                reference = ["--reference", args.reference.resolve()] if args.reference else []
                subprocess.run([sys.executable, "-B", HERE / "edwards/compare.py", "--kamotsu", tool,
                                "--package", work / "trial" / name, *reference], check=True, env=env)
            if args.controls and name in ("blst", "blake2"):
                export = work / ("isolated" if name == "blst" else "adapter")
                reject_zero_weights(tool, export / name, env)


if __name__ == "__main__":
    main()
