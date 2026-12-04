#!/usr/bin/env python3
"""Compare compact Norito String frames and repeated typed Receipt writes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent / "conformance"))
from compare import MAKOTO, cargo_artifact, run, write_probe_manifest


def rust_sources(iroha):
    """Hash the Rust crate's tracked and unignored input files in Git path order."""
    paths = subprocess.check_output(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z", "--",
         "crates/norito"], cwd=iroha
    )
    digest = hashlib.sha256()
    for name in sorted(filter(None, paths.split(b"\0"))):
        path = iroha / os.fsdecode(name)
        if path.is_file():
            with path.open("rb") as source:
                digest.update(name + b"\0" + hashlib.file_digest(source, "sha256").digest())
    return digest.hexdigest()


def build_adapter(tmp, makotoc, batch=False, compare_utf8=False):
    src = tmp / "src"
    src.mkdir()
    write_probe_manifest(tmp)
    shutil.copy(HERE / ("typed_batch.mkt" if batch else "typed.mkt"), src / "main.mkt")
    core = json.loads(run([makotoc, "emit-core"], cwd=tmp, stdout=subprocess.PIPE).stdout)
    ids = {f["name"]["name"]: i for i, f in enumerate(core["fns"])
           if f["name"]["module"] == "main"}
    generated = run([makotoc, "emit-c"], cwd=tmp, stdout=subprocess.PIPE).stdout
    if compare_utf8 and "if (mk_utf8_vector_available &&" not in generated:
        raise RuntimeError("the selected compiler did not emit a switchable UTF-8 fast path")
    (tmp / "codec.c").write_text(generated)
    text_id = next(i for i, t in enumerate(core["types"])
                   if t.get("Struct", {}).get("name") == {"module": "text", "name": "Text"})
    empty = next(i for i, f in enumerate(core["fns"])
                 if f["name"] == {"module": "text", "name": "empty"})
    adapter = f"""
void *makoto_prepare(const uint8_t *data, size_t len) {{
    mk_s{text_id} *value = malloc(sizeof(*value));
    if (!value) abort();
    *value = mk_fn{empty}();
    mk_slice_uint8_t input = {{(uint8_t *)data, len}};
    if (mk_fn{ids['prepare']}(value, &input)) return value;
    free(value);
    return NULL;
}}
void makoto_free(void *value) {{ free(value); }}
"""
    if batch:
        adapter += f"""
uint64_t makoto_receipt_batch(uint8_t *out, size_t cap, const uint8_t *schema,
        const uint8_t *text, size_t len, size_t align, size_t expected,
        uint64_t first, size_t count) {{
    mk_slice_uint8_t dst = {{out, cap}}, hash = {{(uint8_t *)schema, 16}};
    mk_slice_uint8_t input = {{(uint8_t *)text, len}};
    return mk_fn{ids['receipt_batch']}(&dst, &hash, &input, align, expected, first, count);
}}
uint64_t makoto_prepared_receipt_batch(uint8_t *out, size_t cap, const uint8_t *schema,
        const void *value, size_t align, size_t expected, uint64_t first, size_t count) {{
    mk_slice_uint8_t dst = {{out, cap}}, hash = {{(uint8_t *)schema, 16}};
    return mk_fn{ids['receipt_batch_prepared']}(&dst, &hash, (mk_s{text_id} *)value, align, expected, first, count);
}}
"""
    else:
        adapter += f"""
size_t makoto_encode_prepared(uint8_t *out, size_t cap, const uint8_t *schema,
        const void *value, size_t align) {{
    mk_slice_uint8_t dst = {{out, cap}}, hash = {{(uint8_t *)schema, 16}};
    return mk_fn{ids['encode_prepared']}(&dst, &hash, (mk_s{text_id} *)value, align);
}}
void makoto_string_schema(uint8_t *out) {{
    mk_slice_uint8_t hash = {{out, 16}};
    mk_fn{ids['string_schema']}(&hash);
}}
size_t makoto_encode_text(uint8_t *out, size_t cap,
        const uint8_t *schema, const uint8_t *text, size_t len, size_t align) {{
    mk_slice_uint8_t dst = {{out, cap}};
    mk_slice_uint8_t hash = {{(uint8_t *)schema, 16}}, input = {{(uint8_t *)text, len}};
    return mk_fn{ids['encode_text']}(&dst, &hash, &input, align);
}}
size_t makoto_borrow_text(const uint8_t *data, size_t len, const uint8_t *schema, size_t align) {{
    mk_slice_uint8_t frame = {{(uint8_t *)data, len}}, hash = {{(uint8_t *)schema, 16}};
    return mk_fn{ids['borrow_text']}(&frame, &hash, align);
}}
"""
    (tmp / "bridge.c").write_text('#define main makoto_package_main\n#include "codec.c"\n#undef main\n' + adapter)
    flags = ["cc", "-std=c11", "-O3", "-fwrapv", "-fno-strict-aliasing", "-fno-builtin",
             "-D_FORTIFY_SOURCE=0", "-c"]
    run(flags + ["bridge.c", "-o", "bridge.o"], cwd=tmp)
    if compare_utf8:
        run(flags + ["-DMK_UTF8_TEST_PORTABLE", "bridge.c", "-o", "source.o"], cwd=tmp)
    run(flags + [HERE / "clock.c", "-o", "clock.o"], cwd=tmp)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--batch", action="store_true", help="compare typed record batches with a changing counter")
    parser.add_argument("--prevalidated-sweep", action="store_true",
                        help="time only owned String writes across prefix and checksum block boundaries")
    parser.add_argument("--save-binary", type=Path, help="save the exact timed executable for machine-code verification")
    parser.add_argument("--source-utf8", action="store_true",
                        help="also time the original Makoto UTF-8 loops using the same generated C, CRC and Rust codec")
    parser.add_argument("--makotoc", type=Path, help="use a specific compiler executable for before/after measurements")
    parser.add_argument("--iroha", type=Path, default=MAKOTO.parent / "iroha")
    parser.add_argument("--target-slot", help="use an existing named Iroha build lane")
    parser.add_argument("--processes", type=int, default=1,
                        help="repeat each linked benchmark in fresh processes with independent allocations")
    parser.add_argument("--samples", type=int, default=9)
    parser.add_argument("--mib", type=int, default=4, help="UTF-8 text MiB per timed sample")
    args = parser.parse_args()
    if args.save_binary and args.source_utf8:
        parser.error("--save-binary requires a single selected executable")
    if args.prevalidated_sweep and (args.batch or args.source_utf8):
        parser.error("--prevalidated-sweep measures owned Strings only")
    if args.processes < 1:
        parser.error("processes must be positive")
    if not (1 <= args.samples <= 1000 and 1 <= args.mib <= 1024):
        parser.error("samples must be in 1..1000 and MiB per sample in 1..1024")
    iroha = args.iroha.resolve()
    cargo = [iroha / "scripts/cargo_fast.sh", "--stable-local-metadata", "--incremental"]
    if args.target_slot:
        cargo.extend(["--target-slot", args.target_slot])
    rust_before = rust_sources(iroha)
    lib = cargo_artifact(iroha, cargo + ["--", "build", "--release", "--locked", "-p", "norito",
                                         "--lib"], "norito", features={"simd-accel": True})
    rust_after = rust_sources(iroha)
    revision = run(["git", "rev-parse", "HEAD"], cwd=iroha, stdout=subprocess.PIPE).stdout.strip()
    print(f"Iroha {revision}; crates/norito source SHA-256 {rust_after}", flush=True)
    if rust_before != rust_after:
        print(f"Rust crate sources changed during the build from {rust_before} to {rust_after}", flush=True)
    deps = lib.parent if lib.parent.name == "deps" else lib.parent / "deps"
    makotoc = args.makotoc.resolve() if args.makotoc else cargo_artifact(
        MAKOTO, ["cargo", "build", "--locked", "-p", "makotoc"], "makotoc", binary=True)
    with makotoc.open("rb") as executable:
        print(f"makotoc SHA-256 {hashlib.file_digest(executable, 'sha256').hexdigest()}", flush=True)
    with tempfile.TemporaryDirectory(prefix="norito-typed-") as directory:
        tmp = Path(directory)
        # Keep the exact Rust library for every link while other builds use the same lane.
        reference = tmp / lib.name
        shutil.copyfile(lib, reference)
        with reference.open("rb") as library:
            print(f"Rust Norito rlib SHA-256 {hashlib.file_digest(library, 'sha256').hexdigest()}", flush=True)
        build_adapter(tmp, makotoc, batch=args.batch, compare_utf8=args.source_utf8)
        print(run(["cc", "--version"], stdout=subprocess.PIPE).stdout.splitlines()[0], flush=True)
        print(run(["rustc", "--version"], cwd=iroha, stdout=subprocess.PIPE).stdout.strip(), flush=True)
        variants = [("automatic", "bridge.o")]
        if args.source_utf8:
            variants.append(("source loops", "source.o"))
        for selection, obj in variants:
            binary = tmp / "benchmark"
            run(["rustc", "--edition=2024", "-C", "opt-level=3", HERE / ("typed_batch.rs" if args.batch else "typed.rs"),
                 "--extern", f"norito={reference}", "-L", f"dependency={deps}",
                 "-C", f"link-arg={tmp / obj}", "-C", f"link-arg={tmp / 'clock.o'}",
                 "-o", binary], cwd=iroha)
            if args.save_binary:
                shutil.copy2(binary, args.save_binary)
                print("Benchmark executable SHA-256", hashlib.sha256(binary.read_bytes()).hexdigest(), flush=True)
            print("Makoto UTF-8 selection:", selection, flush=True)
            options = ["--prevalidated-sweep"] if args.prevalidated_sweep else []
            for index in range(args.processes):
                if args.processes > 1:
                    print(f"Benchmark process {index + 1} of {args.processes}", flush=True)
                run([binary, str(args.samples), str(args.mib), *options])


if __name__ == "__main__":
    main()
