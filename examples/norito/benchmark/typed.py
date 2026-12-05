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


def build_adapter(tmp, makotoc, batch=False, compare_utf8=False, release=False, archived=False, norito=None):
    src = tmp / "src"
    src.mkdir()
    write_probe_manifest(tmp, proof_profile=None if archived else "makoto-linear/3", norito=norito)
    probe = "typed_batch" if batch else "typed"
    shutil.copy(HERE / f"{probe}.mkt", src / "main.mkt")
    if not archived:
        shutil.copy(HERE / f"{probe}.spec.mkt", src / "main.spec.mkt")
    compiler_env = os.environ.copy()
    compiler_env.setdefault("KAMOTSU_EVIDENCE_CACHE", str(MAKOTO / "target" / "norito-benchmark-evidence"))
    encoded_core = run([makotoc, "emit-core"], cwd=tmp, env=compiler_env, stdout=subprocess.PIPE).stdout.encode()
    core = json.loads(encoded_core)
    (tmp / "benchmark.core.json").write_bytes(encoded_core)
    core_hash = hashlib.sha256(b"makoto.core.v1\0" + encoded_core.removesuffix(b"\n")).hexdigest()
    print(f"Benchmark Makoto Core sha256:{core_hash}", flush=True)
    ids = {f["name"]["name"]: i for i, f in enumerate(core["fns"])
           if f["name"]["module"] == "main"}
    flags = ["--release"] if release else []
    generated = run([makotoc, "emit-c", *flags], cwd=tmp, env=compiler_env, stdout=subprocess.PIPE).stdout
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


def time_binary(binary, args):
    digest = hashlib.sha256(binary.read_bytes()).hexdigest()
    print("Benchmark executable SHA-256", digest, flush=True)
    options = ["--prevalidated-sweep", args.prevalidated_sweep] if args.prevalidated_sweep else []
    for index in range(args.processes):
        if args.processes > 1:
            print(f"Benchmark process {index + 1} of {args.processes}", flush=True)
        run([binary, str(args.samples), str(args.mib), *options])
    if hashlib.sha256(binary.read_bytes()).hexdigest() != digest:
        raise RuntimeError("timed executable changed during measurement")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--batch", action="store_true", help="compare typed record batches with a changing counter")
    parser.add_argument("--prevalidated-sweep", nargs="?", const="standard", choices=("standard", "short"),
                        help="time owned String writes across prefix and checksum boundaries or from 0 to 63 bytes")
    parser.add_argument("--run-binary", type=Path, help="time an already linked benchmark executable")
    parser.add_argument("--save-binary", type=Path, help="save the exact timed executable for machine-code verification")
    parser.add_argument("--save-core", type=Path, help="save the emitted Core of the benchmark program")
    parser.add_argument("--source-utf8", action="store_true",
                        help="also time the original Makoto UTF-8 loops using the same generated C, CRC and Rust codec")
    compiler = parser.add_mutually_exclusive_group()
    compiler.add_argument("--makotoc", type=Path, help="benchmark a specific compiler executable")
    compiler.add_argument("--archived-compiler", type=Path,
                          help="reconstruct the archived benchmark package with its original compiler")
    parser.add_argument("--release", action="store_true", help="use Makoto release-mode lowering")
    parser.add_argument("--norito", type=Path, help="select the Norito package checkout to compile")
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
    if args.run_binary:
        if args.save_binary or args.save_core or args.source_utf8:
            parser.error("--run-binary selects one previously built executable")
        time_binary(args.run_binary.resolve(), args)
        return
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
    selected = args.archived_compiler or args.makotoc
    makotoc = selected.resolve() if selected else cargo_artifact(
        MAKOTO, ["cargo", "build", "--locked", "--release", "-p", "makotoc"], "makotoc", binary=True)
    with makotoc.open("rb") as executable:
        print(f"makotoc SHA-256 {hashlib.file_digest(executable, 'sha256').hexdigest()}", flush=True)
    with tempfile.TemporaryDirectory(prefix="norito-typed-") as directory:
        tmp = Path(directory)
        # Keep the exact Rust library for every link while other builds use the same lane.
        reference = tmp / lib.name
        shutil.copyfile(lib, reference)
        with reference.open("rb") as library:
            print(f"Rust Norito rlib SHA-256 {hashlib.file_digest(library, 'sha256').hexdigest()}", flush=True)
        build_adapter(tmp, makotoc, batch=args.batch, compare_utf8=args.source_utf8, release=args.release,
                      archived=args.archived_compiler is not None, norito=args.norito)
        if args.save_core:
            shutil.copyfile(tmp / "benchmark.core.json", args.save_core)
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
            print("Makoto UTF-8 selection:", selection, flush=True)
            time_binary(binary, args)


if __name__ == "__main__":
    main()
