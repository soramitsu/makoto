#!/usr/bin/env python3
"""Compare compact Norito String frames and repeated typed Receipt writes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE))
from strict_scalar import (FLAGS, ROOT as MAKOTO, SANITIZE, SEED, TOOLCHAIN, bind,
                           bind_clocks, bind_observe, reference_source, run)
sys.path.insert(0, str(HERE.parent / "conformance"))


def build_adapter(tmp, makotoc, batch=False, compare_utf8=False, release=False, archived=False, norito=None, compiler_log=None):
    from compare import write_probe_manifest
    src = tmp / "src"
    src.mkdir()
    write_probe_manifest(tmp, proof_profile=None if archived else "makoto-linear/3", norito=norito)
    probe = "typed_batch" if batch else "typed"
    shutil.copy(HERE / f"{probe}.mkt", src / "main.mkt")
    if not archived:
        shutil.copy(HERE / f"{probe}.spec.mkt", src / "main.spec.mkt")
    compiler_env = os.environ.copy()
    compiler_env.setdefault("KAMOTSU_EVIDENCE_CACHE", str(MAKOTO / "target" / "norito-benchmark-evidence"))
    encoded_core = run([makotoc, "emit-core"], cwd=tmp, env=compiler_env, stdout=subprocess.PIPE,
                       stderr=compiler_log).stdout.encode()
    core = json.loads(encoded_core)
    (tmp / "benchmark.core.json").write_bytes(encoded_core)
    core_hash = hashlib.sha256(b"makoto.core.v1\0" + encoded_core.removesuffix(b"\n")).hexdigest()
    print(f"Benchmark Makoto Core sha256:{core_hash}", flush=True)
    ids = {f["name"]["name"]: i for i, f in enumerate(core["fns"])
           if f["name"]["module"] == "main"}
    flags = ["--release"] if release else []
    generated = run([makotoc, "emit-c", *flags], cwd=tmp, env=compiler_env, stdout=subprocess.PIPE,
                       stderr=compiler_log).stdout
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



def seed_bridge(program, batch):
    """Expose the seed's concrete Text through the same opaque adapter as the release client."""
    def entry(name, result, params):
        pattern = rf"^{result} (f_\d+_{name})\({re.escape(params)}\);$"
        matches = re.findall(pattern, program, re.M)
        if len(matches) != 1:
            raise RuntimeError(f"unexpected seed signature for {name}")
        return matches[0]

    [text] = re.findall(r"^m_bool f_\d+_prepare\((m_record_\d+) \*v_value, m_slice v_bytes\);$", program, re.M)
    prepare = entry("prepare", "m_bool", f"{text} *v_value, m_slice v_bytes")
    empty = entry("empty", text, "void")
    # The two seed outputs include their own model arithmetic runtime and
    # function namespace. Only the public adapter may escape the client.
    internal = re.sub(r"^(?=(?:void|m_\w+) (?:mk_zmag_\w+|f_\w+)\()", "static ", program, flags=re.M)
    bridge = f"""
#define main client_main
{internal}
#undef main
void *makoto_prepare(const uint8_t *data, size_t len) {{
    {text} *value = malloc(sizeof(*value));
    check(value != NULL);
    *value = {empty}();
    if ({prepare}(value, (m_slice){{data, len}})) return value;
    free(value);
    return NULL;
}}
void makoto_free(void *value) {{ free(value); }}
"""
    output = "m_bytes v_out, m_slice v_schema, "
    prepared = f"const {text} *v_value, m_usize v_align"
    raw = "m_slice v_text, m_usize v_align"
    if batch:
        more = ", m_usize v_expected, m_u64 v_first, m_usize v_count"
        encode = entry("receipt_batch", "m_u64", output + raw + more)
        owned = entry("receipt_batch_prepared", "m_u64", output + prepared + more)
        return bridge + f"""
uint64_t makoto_receipt_batch(uint8_t *out, size_t cap, const uint8_t *schema,
        const uint8_t *data, size_t len, size_t align, size_t expected, uint64_t first, size_t count) {{
    return {encode}((m_bytes){{out, cap}}, (m_slice){{schema, 16}}, (m_slice){{data, len}},
                    align, expected, first, count);
}}
uint64_t makoto_prepared_receipt_batch(uint8_t *out, size_t cap, const uint8_t *schema,
        const void *value, size_t align, size_t expected, uint64_t first, size_t count) {{
    return {owned}((m_bytes){{out, cap}}, (m_slice){{schema, 16}}, value, align, expected, first, count);
}}
"""
    schema = entry("string_schema", "void", "m_bytes v_out")
    encode = entry("encode_text", "m_usize", output + raw)
    owned = entry("encode_prepared", "m_usize", output + prepared)
    borrow = entry("borrow_text", "m_usize", "m_slice v_input, m_slice v_schema, m_usize v_align")
    return bridge + f"""
void makoto_string_schema(uint8_t *out) {{ {schema}((m_bytes){{out, 16}}); }}
size_t makoto_encode_text(uint8_t *out, size_t cap, const uint8_t *schema,
        const uint8_t *data, size_t len, size_t align) {{
    return {encode}((m_bytes){{out, cap}}, (m_slice){{schema, 16}}, (m_slice){{data, len}}, align);
}}
size_t makoto_encode_prepared(uint8_t *out, size_t cap, const uint8_t *schema,
        const void *value, size_t align) {{
    return {owned}((m_bytes){{out, cap}}, (m_slice){{schema, 16}}, value, align);
}}
size_t makoto_borrow_text(const uint8_t *data, size_t len, const uint8_t *schema, size_t align) {{
    return {borrow}((m_slice){{data, len}}, (m_slice){{schema, 16}}, align);
}}
"""


def driver_source(tmp, seed, batch):
    local = tmp / "driver"
    local.mkdir()
    modules = ["hooks", "timing", "typed_api", "typed_corpus", "typed_reference"]
    for name in [*modules, "typed_driver"]:
        shutil.copyfile(HERE / f"{name}.mkt", local / f"{name}.mkt")
    workload = "batch_workload" if batch else "string_workload"
    shutil.copyfile(HERE / f"{workload}.mkt", local / "workload.mkt")
    source = subprocess.check_output([
        "sh", TOOLCHAIN / "maintainer/reference-input.sh", local / "typed_driver.mkt", tmp / "driver-src",
        "bytes", "decimal", "little_endian", "utf8", "leb128", "--", *modules, "workload",
    ])
    program = bind_observe(bind_clocks(subprocess.check_output([seed], input=source).decode()))
    program = bind(program, "reference_crc", r"m_u64 @\(m_slice v_data\)", """
    extern uint64_t reference_crc(const uint8_t *, size_t);
    return reference_crc(v_data.data, v_data.len);
""")
    # The driver runs on one thread. Slots are indices, never addresses
    # supplied by the caller. Only this adapter can access the opaque Text.
    program = "static void *retained[16];\n" + program
    program = bind(program, "prepare", r"m_bool @\(m_usize v_slot, m_slice v_input\)", """
    extern void *makoto_prepare(const uint8_t *, size_t);
    check(v_slot < 16 && !retained[v_slot]);
    retained[v_slot] = makoto_prepare(v_input.data, v_input.len);
    return retained[v_slot] != NULL;
""")
    program = bind(program, "release", r"void @\(m_usize v_slot\)", """
    extern void makoto_free(void *);
    check(v_slot < 16 && retained[v_slot]);
    makoto_free(retained[v_slot]);
    retained[v_slot] = NULL;
""")
    # Both archived roots have alignment 8 and a 16-byte schema.
    prefix = r"@\(m_bytes v_out, m_slice v_schema, "
    output = "v_out.data, v_out.len, v_schema.data"
    if batch:
        more = r", m_usize v_expected, m_u64 v_first, m_usize v_count\)"
        program = bind(program, "batch", "m_u64 " + prefix + "m_slice v_input" + more, f"""
    extern uint64_t makoto_receipt_batch(uint8_t *, size_t, const uint8_t *, const uint8_t *,
                                         size_t, size_t, size_t, uint64_t, size_t);
    check(v_schema.len == 16);
    return makoto_receipt_batch({output}, v_input.data, v_input.len, 8, v_expected, v_first, v_count);
""")
        return bind(program, "batch_prepared", "m_u64 " + prefix + "m_usize v_slot" + more, f"""
    extern uint64_t makoto_prepared_receipt_batch(uint8_t *, size_t, const uint8_t *, const void *,
                                                  size_t, size_t, uint64_t, size_t);
    check(v_schema.len == 16 && v_slot < 16 && retained[v_slot]);
    return makoto_prepared_receipt_batch({output}, retained[v_slot], 8, v_expected, v_first, v_count);
""")
    program = bind(program, "string_schema", r"void @\(m_bytes v_out\)", """
    extern void makoto_string_schema(uint8_t *);
    check(v_out.len == 16);
    makoto_string_schema(v_out.data);
""")
    program = bind(program, "encode", "m_usize " + prefix + r"m_slice v_input\)", f"""
    extern size_t makoto_encode_text(uint8_t *, size_t, const uint8_t *, const uint8_t *, size_t, size_t);
    check(v_schema.len == 16);
    return makoto_encode_text({output}, v_input.data, v_input.len, 8);
""")
    program = bind(program, "encode_prepared", "m_usize " + prefix + r"m_usize v_slot\)", f"""
    extern size_t makoto_encode_prepared(uint8_t *, size_t, const uint8_t *, const void *, size_t);
    check(v_schema.len == 16 && v_slot < 16 && retained[v_slot]);
    return makoto_encode_prepared({output}, retained[v_slot], 8);
""")
    return bind(program, "borrow", r"m_usize @\(m_slice v_frame, m_slice v_schema\)", """
    extern size_t makoto_borrow_text(const uint8_t *, size_t, const uint8_t *, size_t);
    check(v_schema.len == 16);
    return makoto_borrow_text(v_frame.data, v_frame.len, v_schema.data, 8);
""")


def time_binary(binary, args):
    digest = hashlib.sha256(binary.read_bytes()).hexdigest()
    print("Benchmark executable SHA-256", digest, flush=True)
    options = ["--prevalidated-sweep", args.prevalidated_sweep] if args.prevalidated_sweep else []
    if args.controls_only:
        options = ["--controls-only"]
    for index in range(args.processes):
        if args.processes > 1:
            print(f"Benchmark process {index + 1} of {args.processes}", flush=True)
        run([binary, str(args.samples), str(args.mib), *options])
    if hashlib.sha256(binary.read_bytes()).hexdigest() != digest:
        raise RuntimeError("timed executable changed during measurement")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--batch", action="store_true", help="write Receipt batches with changing counters")
    parser.add_argument("--prevalidated-sweep", nargs="?", const="standard", choices=("standard", "short"),
                        help="measure owned String writes at boundaries or selected lengths from 0 to 63")
    parser.add_argument("--run-binary", type=Path, help="time a previously saved executable")
    parser.add_argument("--save-binary", type=Path, help="retain the exact timed executable")
    parser.add_argument("--save-core", type=Path, help="retain Core emitted by the selected package compiler")
    parser.add_argument("--seed", type=Path, default=SEED, help="self-hosted compiler for the driver and reference")
    parser.add_argument("--check", action="store_true", help="enable ASan and UBSan")
    parser.add_argument("--source-utf8", action="store_true", help="also time the Makoto UTF-8 block loop")
    parser.add_argument("--source-check", action="store_true", help="run the original package and client tests")
    parser.add_argument("--controls-only", action="store_true", help="run the full preflight without timing")
    compiler = parser.add_mutually_exclusive_group()
    compiler.add_argument("--makotoc", type=Path, help="use a specified package compiler for the typed client")
    compiler.add_argument("--archived-compiler", type=Path, help="reconstruct the historical client without contracts")
    parser.add_argument("--release", action="store_true", help="require release-mode lowering by the package compiler")
    parser.add_argument("--norito", type=Path, help="Norito package for the selected package compiler")
    parser.add_argument("--processes", type=int, default=1, help="repeat a linked benchmark in fresh processes")
    parser.add_argument("--samples", type=int, default=9)
    parser.add_argument("--mib", type=int, default=4, help="UTF-8 text MiB per timed sample")
    args = parser.parse_args()
    selected = args.archived_compiler or args.makotoc
    if args.save_binary and args.source_utf8:
        parser.error("--save-binary requires a single executable")
    if args.prevalidated_sweep and (args.batch or args.source_utf8 or args.controls_only):
        parser.error("--prevalidated-sweep measures owned Strings only")
    if args.processes < 1:
        parser.error("processes must be positive")
    if not (1 <= args.samples <= 1000 and 1 <= args.mib <= 1024):
        parser.error("samples must be in 1..1000 and MiB per sample in 1..1024")
    if args.run_binary:
        if (args.save_binary or args.save_core or args.source_utf8 or args.source_check or
                args.release or args.check or selected or args.norito):
            parser.error("--run-binary cannot be combined with build options")
        time_binary(args.run_binary.resolve(strict=True), args)
        return
    if (args.release or args.save_core or args.norito) and not selected:
        parser.error("Core, release and local packages require an explicit --makotoc or --archived-compiler")
    if selected and (args.check or args.source_check):
        parser.error("--check and --source-check exercise the self-hosted client")
    if args.source_check and (args.controls_only or args.source_utf8 or args.save_binary or args.prevalidated_sweep):
        parser.error("--source-check runs the unmodified package tests alone")
    seed = args.seed.resolve(strict=True)
    print("Makoto seed SHA-256", hashlib.sha256(seed.read_bytes()).hexdigest(), flush=True)
    print(run(["cc", "--version"], stdout=subprocess.PIPE).stdout.splitlines()[0], flush=True)
    flags = [*FLAGS, *(SANITIZE if args.check else [])]
    if args.check:
        print("Sanitized run, timings include instrumentation", flush=True)
    with tempfile.TemporaryDirectory(prefix="norito-typed-") as directory:
        tmp = Path(directory).resolve()
        if selected:
            compiler = selected.resolve(strict=True)
            print("makotoc SHA-256", hashlib.sha256(compiler.read_bytes()).hexdigest(), flush=True)
            build_adapter(tmp, compiler, batch=args.batch, compare_utf8=args.source_utf8, release=args.release,
                          archived=args.archived_compiler is not None, norito=args.norito)
            if args.save_core:
                shutil.copyfile(tmp / "benchmark.core.json", args.save_core)
        else:
            from typed_client import generate
            client = generate(tmp, seed, args.batch, args.source_check)
            if args.source_check:
                (tmp / "codec.c").write_text(client)
                run(["cc", *flags, "-DMAKOTO_TEST", "codec.c", "-o", "tests"], cwd=tmp)
                run([tmp / "tests"], cwd=tmp)
                print("Original Norito package and typed client checks passed")
                return
            (tmp / "bridge.c").write_text(seed_bridge(client, args.batch))
            cc = ["cc", *flags, "-I", MAKOTO / "crates/makoto-cgen/src", "-c", "bridge.c"]
            run([*cc, "-o", "bridge.o"], cwd=tmp)
            if args.source_utf8:
                run([*cc, "-DMK_UTF8_TEST_PORTABLE", "-o", "source.o"], cwd=tmp)
            run(["cc", *flags, "-c", HERE / "clock.c", "-o", "clock.o"], cwd=tmp)

        (tmp / "reference.c").write_text(reference_source(seed))
        (tmp / "driver.c").write_text(driver_source(tmp, seed, args.batch))
        run(["cc", *flags, "-c", "reference.c", "-o", "reference.o"], cwd=tmp)
        variants = [("automatic", "bridge.o")]
        if args.source_utf8:
            variants.append(("source loops", "source.o"))
        for selection, obj in variants:
            print("Makoto UTF-8 selection:", selection, flush=True)
            link = ["cc", *flags, "driver.c", "reference.o", "clock.o", obj]
            run([*link, "-DMAKOTO_TEST", "-o", "driver-tests"], cwd=tmp)
            run([tmp / "driver-tests"], cwd=tmp)
            binary = tmp / "benchmark"
            run([*link, "-o", binary], cwd=tmp)
            if args.save_binary:
                shutil.copy2(binary, args.save_binary)
            time_binary(binary, args)


if __name__ == "__main__":
    main()
