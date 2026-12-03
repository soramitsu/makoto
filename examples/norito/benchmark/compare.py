#!/usr/bin/env python3
"""Measure optimized uncompressed dense frame reads and writes with a common native timing loop."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent / "conformance"))
from compare import MAKOTO, cargo_artifact, run, write_probe_manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--iroha", type=Path, default=MAKOTO.parent / "iroha")
    parser.add_argument("--target-slot", help="use an existing named Iroha build lane")
    parser.add_argument("--read", action="store_true", help="validate prepared dense frames with both readers")
    parser.add_argument("--portable", action="store_true",
                        help="compare complete frames with portable CRCs in both implementations")
    parser.add_argument("--samples", type=int, default=7)
    parser.add_argument("--mib", type=int, default=8, help="payload MiB per timed sample")
    args = parser.parse_args()
    if not (1 <= args.samples <= 1000 and 1 <= args.mib <= 1024):
        parser.error("samples must be in 1..1000 and MiB per sample in 1..1024")
    iroha = args.iroha.resolve()
    cargo = [iroha / "scripts/cargo_fast.sh", "--stable-local-metadata", "--incremental"]
    if args.target_slot:
        cargo += ["--target-slot", args.target_slot]
    rust_args = cargo + ["--", "build", "--release", "--locked", "-p", "norito", "--lib"]
    if args.portable:
        # Keep the other node-codec leaves identical to the default Rust build.
        with (iroha / "crates/norito/Cargo.toml").open("rb") as manifest:
            features = tomllib.load(manifest)["features"]["node-codec"]
        if "simd-accel" not in features:
            parser.error("this Norito checkout has no simd-accel leaf in node-codec")
        rust_args += ["--no-default-features", "--features",
                      ",".join(f for f in features if f != "simd-accel")]
    lib = cargo_artifact(iroha, rust_args, "norito", features={"simd-accel": not args.portable})
    deps = lib.parent if lib.parent.name == "deps" else lib.parent / "deps"
    makotoc = cargo_artifact(MAKOTO, ["cargo", "build", "--locked", "-p", "makotoc"], "makotoc", binary=True)
    with tempfile.TemporaryDirectory(prefix="norito-benchmark-") as tmpdir:
        tmp = Path(tmpdir)
        src = tmp / "src"
        src.mkdir()
        write_probe_manifest(tmp)
        shutil.copy(HERE / ("read_entry.mkt" if args.read else "entry.mkt"), src / "main.mkt")
        # The bootstrap C backend uses private numbered function symbols. Resolve
        # our one adapter by its qualified Core name in this exact compilation.
        core = json.loads(run([makotoc, "emit-core"], cwd=tmp, stdout=subprocess.PIPE).stdout)
        fn_id = next(i for i, f in enumerate(core["fns"])
                     if f["name"] == {"module": "main", "name": "validate" if args.read else "encode"})
        generated = run([makotoc, "emit-c"], cwd=tmp, stdout=subprocess.PIPE).stdout
        (tmp / "codec.c").write_text(generated)
        adapter = f"""size_t makoto_read_dense(const uint8_t *data, size_t used, const uint8_t *schema, size_t size) {{
    mk_slice_uint8_t input = {{(uint8_t *)data, used}}, identity = {{(uint8_t *)schema, 16}};
    return mk_fn{fn_id}(&input, &identity, size);
}}""" if args.read else f"""uint64_t makoto_dense_frame(uint8_t *out, uint64_t cap, uint8_t *schema, uint8_t *body, uint64_t size) {{
    mk_slice_uint8_t destination = {{out, cap}}, identity = {{schema, 16}}, payload = {{body, size}};
    return mk_fn{fn_id}(&destination, &identity, &payload);
}}"""
        (tmp / "bridge.c").write_text(f"""
#define main makoto_package_main
#include "codec.c"
#undef main
{adapter}
""")
        flags = ["cc", "-std=c11", "-O3", "-fwrapv", "-fno-strict-aliasing", "-fno-builtin", "-D_FORTIFY_SOURCE=0"]
        portable = ["-DMK_CRC64_TEST_PORTABLE"]
        run(flags + (portable if args.portable else []) + ["-c", "bridge.c", "-o", "bridge.o"], cwd=tmp)
        run(flags + ["-c", HERE / "clock.c", "-o", "clock.o"], cwd=tmp)
        objects = [tmp / "bridge.o", tmp / "clock.o"]
        if not args.read:
            # Expose the same portable kernel that codegen selects on targets
            # without polynomial multiply. This object is used only for CRC timings.
            (tmp / "portable.c").write_text("""
#define main makoto_portable_package_main
#include "codec.c"
#undef main
uint64_t makoto_portable_crc(const uint8_t *data, size_t size) {
    return mk_crc64_portable(data, size);
}
""")
            run(flags + portable + ["-c", "portable.c", "-o", "portable.o"], cwd=tmp)
            objects.append(tmp / "portable.o")
        binary = tmp / "benchmark"
        driver = HERE / ("read.rs" if args.read else "driver.rs")
        link = [arg for obj in objects for arg in ("-C", f"link-arg={obj}")]
        run(["rustc", "--edition=2024", "-C", "opt-level=3", driver,
             "--extern", f"norito={lib}", "-L", f"dependency={deps}", *link, "-o", binary], cwd=iroha)
        print(run(["cc", "--version"], stdout=subprocess.PIPE).stdout.splitlines()[0], flush=True)
        print(run(["rustc", "--version"], cwd=iroha, stdout=subprocess.PIPE).stdout.strip(), flush=True)
        run([binary, str(args.samples), str(args.mib), "portable" if args.portable else "automatic"])


if __name__ == "__main__":
    main()
