"""Compare BLAKE3 streams with the archived XOF prefixes.

Use --seed PATH --reference-only to compare the independent one-shot
Makoto implementation with the archive without loading a trial export.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
TREE = "sha256:6b262aacffe75ccd25a56258c8fbf9403bd811e07a4611f6592e1a0d43407fd9"
VECTORS = "258f7f5157a33f2dc2ffa6d5923c25172793cf3c71db6d60779d68b65d10fae3"
INVENTORY = "1996f00d430ef37e3ac144ee0f6c3f132588ec5f84086e76fe580e38d86738bf"
MANIFEST = """[package]
name = "harness"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[dependencies]
blake3 = {path="../blake3"}

[capabilities]
time = true
"""
OPEN = {
    "rust_prefixes": range(17, 45, 3),
    "rust_derive_key_and_extended_output_for_empty_and_tree_inputs": (8, 24),
}
CONTROLS = [
    ("start", "start_mode(IV, 0)", "start_mode(IV, 32)", ["s2.postcondition.2", "s2.postcondition.3"]),
    ("stack_cv", "at + 7", "at + 8", ["s22.bounds.1", "s25.postcondition.1"]),
    ("push", "state.used > 64", "state.used >= 64", ["s18.postcondition.5", "s18.postcondition.6"]),
    ("advance", "n = n / 2;", "n = n / 3;",
     ["s14.invariant_preserved.1", "s14.invariant_preserved.2", "s14.invariant_preserved.3"]),
    ("advance", "state.chunk = next;", "state.chunk = 0;", ["s53.postcondition.2", "s53.postcondition.3"]),
    ("permute", "b = r(b ^ c, 7);", "b = r(b ^ c, 8);", ["s3.invariant_preserved.2"]),
    ("fold_stack", "depth - n), cv", "depth - depth), cv", ["s5.invariant_preserved.2"]),
    ("output_block", "node.flags | 8", "node.flags | 4", ["s6.postcondition.1"]),
    ("finish", "w[i / 4]", "w[i / 8]", ["s6.invariant_preserved.2"]),
    ("output_byte", "words[j / 4]", "words[j / 8]", ["s10.postcondition.1", "s10.postcondition.2"]),
]


def generate(seed, work):
    source = HERE / "blake3_reference.mkt"
    translation = work / "reference.c"
    reference = work / "reference"
    with source.open("rb") as program, translation.open("wb") as output:
        subprocess.run([seed], stdin=program, stdout=output, check=True)
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-Werror=return-type",
                    "-Werror=incompatible-pointer-types", translation, "-o", reference], check=True)
    return subprocess.check_output([reference], stdin=subprocess.DEVNULL)


def reference_bytes(bundled, external=None):
    data = bundled.read_bytes()
    if hashlib.sha256(data).hexdigest() != VECTORS:
        raise RuntimeError("Review the bundled Rust BLAKE3 vectors")
    if external is not None and external != data:
        raise RuntimeError("BLAKE3 outputs differ from the bundled vectors")
    return data


def controls(tool, work, env):
    if __package__:
        from .check import ordered_ids_and_classes
    else:
        from check import ordered_ids_and_classes
    from libraries.studies.configuration.controls import edit, outcomes
    from libraries.studies.qualification import require
    from report import read

    report = work / "coverage.json"
    package = work / "harness"
    subprocess.run([tool, "proof-coverage", "--report", report], cwd=package, env=env, check=True)
    rows = read(report, "harness", TREE)
    require(ordered_ids_and_classes(rows) == INVENTORY, "Review the BLAKE3 obligation IDs and classes")
    expected = {f"blake3::{name}#s{n}.assert.1" for name, steps in OPEN.items() for n in steps}
    pending = {key for key, row in rows.items() if not row["replayed"]}
    require(len(rows) == 678 and pending == expected and all(rows[k]["class"] == "assert" for k in pending),
            f"Review BLAKE3 wide consumer goal inventory and remaining assertions {pending ^ expected}")
    print(f"BLAKE3 wide consumer replayed {len(rows) - len(pending)}/{len(rows)} obligations", flush=True)
    path = work / "blake3/src/blake3.mkt"
    original = path.read_text(encoding="utf-8")
    for item, before, after, suffixes in CONTROLS:
        path.write_bytes(edit(original, item, before, after).encode())
        prefix = f"blake3::{item}"
        proc = subprocess.run([tool, "--message-format", "json", "prove", "--native-proofs", "--item", prefix],
                              cwd=package, env=env, text=True, capture_output=True)
        result = [json.loads(line) for line in proc.stdout.splitlines() if line]
        reopened = [f"{prefix}#{suffix}" for suffix in suffixes]
        require(outcomes(result, proc.returncode, reopened) == [key for key in rows if key.startswith(prefix + "#")],
                f"Changed BLAKE3 proof inventory for {item}")
        print(f"Changing {before!r} reopened {', '.join(reopened)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, nargs="?", help="complete iroha or iroha_p2p trial export")
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("--seed", type=Path, help="Makoto compiler for the independent one-shot reference")
    inputs.add_argument("--vectors", type=Path, help="directory with previously generated reference.txt")
    parser.add_argument("--reference-only", action="store_true", help="compare the reference bytes and stop")
    parser.add_argument("--driver", type=Path, help="previously built blake3.rs")
    parser.add_argument("--controls", action="store_true", help="also check proof coverage and reject altered streams")
    parser.add_argument("--kamotsu", type=Path, default=HERE.parents[3] / "target/release/kamotsu")
    args = parser.parse_args()
    if args.reference_only:
        if not (args.seed or args.vectors):
            parser.error("--reference-only requires --seed or --vectors")
        if args.export or args.driver or args.controls:
            parser.error("--reference-only cannot check an export, run a driver or check proof controls")
    elif not args.driver and (args.seed or not args.controls):
        parser.error("the historical interpreter study requires --driver PATH. "
                     "For the Makoto runtime use sh selfhost/maintainer/vectors.sh --blake3-stream BLAKE3_PACKAGE")
    with tempfile.TemporaryDirectory(prefix="makoto-blake3-") as tmp:
        work = Path(tmp).resolve()
        external = None
        if args.seed:
            external = generate(args.seed.resolve(), work)
        elif args.vectors:
            external = (args.vectors / "reference.txt").read_bytes()
        data = reference_bytes(HERE / "blake3_vectors.txt", external)
        if args.reference_only:
            print(f"Matched {len(data.splitlines())} BLAKE3 records and {len(data)} bytes")
            return
        # Only the historical study needs the export and proof tooling.
        import sys
        sys.path[:0] = [str(HERE.parents[3]), str(HERE.parent), str(HERE)]
        from libraries import checkout
        from libraries.studies.qualification import isolated_env, require
        from report import inventory

        if args.export:
            source = args.export.resolve()
            name, _, tree = inventory(source)
            require(name in ("iroha", "iroha_p2p"), "Expected a client or peer export")
            print(f"Source tree {tree}", flush=True)
            shutil.copytree(source / "blake3", work / "blake3", ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
        else:
            libraries = HERE.parents[2]
            pins = checkout.load_export_sources(libraries)
            trial = checkout.release_patches(HERE.parent, pins)
            checkout.export_package(libraries, work, "blake3", pins["blake3"], trial["blake3"])
        # Keep the original proof job's interpreter build until its
        # per-goal and step-count checks have a self-hosted replacement.
        if args.driver:
            driver = args.driver.resolve()
        else:
            from check import compile_driver
            driver = compile_driver(work, "blake3")
        env = isolated_env(work)
        env.setdefault("KAMOTSU_JOBS", "3")
        package = work / "harness"
        (package / "src").mkdir(parents=True)
        # TREE binds the exact source bytes, including LF on Windows.
        (package / "Kamotsu.toml").write_bytes(MANIFEST.encode())
        (package / "src/main.mkt").write_bytes(b"fn main() uses time { let now = os_steady_ms(); }\n")
        subprocess.run([driver, package, TREE], cwd=work, input=data, env=env, check=True)
        if args.controls:
            tool = work / "kamotsu"
            shutil.copy2(args.kamotsu, tool)
            tool.chmod(0o555)
            controls(tool, work, env)


if __name__ == "__main__":
    main()
