#!/usr/bin/env python3
"""Compare public Norito literal formatting and parsing across Makoto and Rust."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent / "conformance"))
from compare import MAKOTO, cargo_artifact, run, write_probe_manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--iroha", type=Path, default=MAKOTO.parent / "iroha")
    parser.add_argument("--target-slot", help="use an existing named Iroha build lane")
    parser.add_argument("--makotoc", type=Path, help="use a particular compiler executable")
    parser.add_argument("--source-crc", action="store_true",
                        help="also time the checked source CRC loop in the same generated C")
    parser.add_argument("--samples", type=int, default=15)
    parser.add_argument("--mib", type=int, default=2, help="MiB of body bytes per timed sample")
    args = parser.parse_args()
    if not (1 <= args.samples <= 1000 and 1 <= args.mib <= 1024):
        parser.error("samples must be in 1..1000 and MiB must be in 1..1024")
    iroha = args.iroha.resolve()
    cargo = [iroha / "scripts/cargo_fast.sh", "--stable-local-metadata", "--incremental"]
    if args.target_slot:
        cargo.extend(["--target-slot", args.target_slot])
    lib = cargo_artifact(iroha, cargo + ["--", "build", "--release", "--locked", "-p", "norito",
                                         "--lib"], "norito", features={"simd-accel": True})
    deps = lib.parent if lib.parent.name == "deps" else lib.parent / "deps"
    compiler = args.makotoc.resolve() if args.makotoc else cargo_artifact(
        MAKOTO, ["cargo", "build", "--release", "--locked", "-p", "makotoc"], "makotoc", binary=True)
    with compiler.open("rb") as exe:
        print("makotoc SHA-256", hashlib.file_digest(exe, "sha256").hexdigest(), flush=True)
    print(run(["cc", "--version"], stdout=subprocess.PIPE).stdout.splitlines()[0], flush=True)
    print(run(["rustc", "--version"], cwd=iroha, stdout=subprocess.PIPE).stdout.strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="norito-literal-") as directory:
        tmp = Path(directory)
        # Cargo can republish a lane's rlib during this run. Both linked binaries use this copy.
        reference = tmp / lib.name
        shutil.copyfile(lib, reference)
        with reference.open("rb") as archive:
            print("Rust Norito rlib SHA-256", hashlib.file_digest(archive, "sha256").hexdigest(), flush=True)
        print("Iroha HEAD", run(["git", "rev-parse", "HEAD"], cwd=iroha,
                                 stdout=subprocess.PIPE).stdout.strip(), flush=True)
        print("Iroha Norito working tree against HEAD", flush=True)
        run(["git", "status", "--short", "--untracked-files=all", "--", "crates/norito"], cwd=iroha)
        (tmp / "src").mkdir()
        write_probe_manifest(tmp)
        shutil.copyfile(HERE / "literal.mkt", tmp / "src/main.mkt")
        core = json.loads(run([compiler, "emit-core"], cwd=tmp, stdout=subprocess.PIPE).stdout)
        ids = {fn["name"]["name"]: i for i, fn in enumerate(core["fns"])
               if fn["name"]["module"] == "main"}
        generated = run([compiler, "emit-c"], cwd=tmp, stdout=subprocess.PIPE).stdout
        if args.source_crc and not all(marker in generated for marker in (
                "if (mk_ccitt_available &&", "return mk_crc16_ccitt(", "#ifdef MK_CCITT_TEST_SOURCE")):
            raise RuntimeError("selected compiler did not emit the switchable CRC-16 call")
        adapter = f"""
size_t benchmark_format(uint8_t *out, size_t cap, const uint8_t *tag, size_t ntag,
                        const uint8_t *body, size_t nbody) {{
    mk_slice_uint8_t dst = {{out, cap}}, t = {{(uint8_t *)tag, ntag}}, b = {{(uint8_t *)body, nbody}};
    return mk_fn{ids['format_literal']}(&dst, &t, &b);
}}
uint64_t benchmark_parse(const uint8_t *tag, size_t ntag, const uint8_t *data, size_t len) {{
    mk_slice_uint8_t t = {{(uint8_t *)tag, ntag}}, src = {{(uint8_t *)data, len}};
    return mk_fn{ids['parse_literal']}(&t, &src);
}}
"""
        (tmp / "bridge.c").write_text("#define main makoto_package_main\n" + generated +
                                      "\n#undef main\n" + adapter)
        cc = ["cc", "-std=c11", "-O3", "-fwrapv", "-fno-strict-aliasing", "-fno-builtin",
              "-D_FORTIFY_SOURCE=0", "-c"]
        run(cc + [HERE / "clock.c", "-o", "clock.o"], cwd=tmp)
        for mode in (["automatic", "source"] if args.source_crc else ["automatic"]):
            extra = ["-DMK_CCITT_TEST_SOURCE"] if mode == "source" else []
            run(cc + extra + ["bridge.c", "-o", "bridge.o"], cwd=tmp)
            binary = tmp / "benchmark"
            run(["rustc", "--edition=2024", "-C", "opt-level=3", HERE / "literal.rs",
                 "--extern", f"norito={reference}", "-L", f"dependency={deps}",
                 "-C", f"link-arg={tmp / 'bridge.o'}", "-C", f"link-arg={tmp / 'clock.o'}",
                 "-o", binary], cwd=iroha)
            print("CRC-16 selection", mode, flush=True)
            run([binary, str(args.samples), str(args.mib)])


if __name__ == "__main__":
    main()
