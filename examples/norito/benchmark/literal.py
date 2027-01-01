#!/usr/bin/env python3
"""Measure Norito text literals with the self-hosted Makoto compiler."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from strict_scalar import (FLAGS, ROOT, SANITIZE, SEED, TOOLCHAIN, bind, bind_clocks,
                           bind_observe, run)

KERNELS = ROOT / "crates/makoto-cgen/src"
CATALOG = TOOLCHAIN / "norito-pinned"
# All 64 tag, body and checksum spellings, independently reproduced with
# CRC-16/IBM-3740 over the UTF-8 prefix including the colon.
VECTORS = "1bfcb7e36f34456e6c7e5b19ab74eaa6015e14ae4d6e7dfb0b57f545f041ab4a"
PINNED = {
    "literal.mkt": "281e944f9b9366588a997c1573608329ae1e647629d3cd418c98ee5edc5d09e5",
    "literal.spec.mkt": "9213a886a0aaa162bb477062797c2aabee30eb44cc6467a504989896adc27ee8",
    "simdutf8.spec.mkt": "f112bff6a70de91f4b5e8afc1ade064609512358391a6e171ac470961be9f325",
}


def group_recursion(local):
    # Only the two model recurrences change. Preserve every executable
    # function, loop invariant, precondition and postcondition.
    blocks = (HERE / "literal_blocks.spec.mkt").read_text()
    crc, ascii_step = blocks.split("// --- simdutf8.spec.mkt ---\n")
    literal = local / "literal.spec.mkt"
    text = literal.read_text()
    literal.write_text(text[:text.index("spec fn crc(")] + crc
                       + text[text.index("spec fn hex_digit("):])
    utf8 = local / "simdutf8.spec.mkt"
    text = utf8.read_text()
    step = "walk(data, at + 1, end)"
    if text.count(step) != 1:
        raise RuntimeError("changed ASCII recursion site")
    utf8.write_text(ascii_step + "\n" + text.replace(
        step, "walk(data, at + ascii_step(data, at, end), end)"))


def build_source(tmp, seed, source_check):
    local = tmp / "local"
    local.mkdir()
    for name in ("literal_workload", "hooks", "timing", "literal_kernel"):
        shutil.copyfile(HERE / f"{name}.mkt", local / f"{name}.mkt")
    shutil.copyfile(HERE / "literal.mkt", local / "client.mkt")
    shutil.copyfile(HERE.parent / "conformance/reference_literals.mkt", local / "reference_literals.mkt")
    for name, package in (("literal", "norito"), ("payload", "norito"), ("simdutf8", "simdutf8")):
        for path in (CATALOG / package / "src").glob(f"{name}.*mkt"):
            shutil.copyfile(path, local / path.name)
    for name, digest in PINNED.items():
        if sha256((local / name).read_bytes()).hexdigest() != digest:
            raise RuntimeError(f"changed {name}, review literal benchmark controls")
    if source_check:
        group_recursion(local)
    source = subprocess.check_output([
        "sh", TOOLCHAIN / "maintainer/reference-input.sh", local / "literal_workload.mkt", tmp / "src",
        "bytes", "decimal", "utf8", "--", "hooks", "timing", "literal_kernel",
        "reference_literals", "literal", "payload", "simdutf8", "client",
    ])
    program = bind_observe(bind_clocks(subprocess.check_output([seed], input=source).decode()))
    program = bind(program, "native_valid", r"m_bool @\(m_slice v_data\)",
                   "    return !v_data.len || mk_utf8_valid(v_data.data, v_data.len);")
    program = bind(program, "accelerated", r"m_bool @\(void\)", "    return mk_ccitt_available;")
    program = bind(program, "native_crc", r"m_u16 @\(m_slice v_data\)",
                   "    return mk_crc16_ccitt(v_data.data, v_data.len);")
    # Include the existing kernels once, after the generated runtime headers.
    marker = "\n#include <stdint.h>\n"
    if program.count(marker) != 1:
        raise RuntimeError("unexpected generated runtime includes")
    headers = ('#include <stddef.h>\n#include <string.h>\n#include "crc16.c"\n#include "utf8.c"\n'
               '_Static_assert(mk_ccitt_available == EXPECT_NATIVE, "wrong CRC selection");\n')
    (tmp / "driver.c").write_text(program.replace(marker, marker + headers))


def check_vectors(cmd, mode, *worker):
    vectors = subprocess.check_output([*cmd, "vectors", *worker], cwd=cmd[0].parent)
    if len(vectors) != 133728 or sha256(vectors).hexdigest() != VECTORS:
        raise RuntimeError(f"changed {mode} Norito literal vectors")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=Path, default=SEED)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--source-crc", action="store_true",
                       help="also time the bitwise Makoto CRC loop with the same native UTF-8 kernel")
    modes.add_argument("--source-check", action="store_true",
                       help="exercise the public API on all sizes with grouped specification recursion")
    parser.add_argument("--samples", type=int, default=15)
    parser.add_argument("--mib", type=int, default=2, help="MiB of body bytes per timed sample")
    parser.add_argument("--check", action="store_true", help="run with ASan and UBSan")
    args = parser.parse_args()
    if not (1 <= args.samples <= 1000 and 1 <= args.mib <= 1024):
        parser.error("samples must be in 1..1000 and MiB in 1..1024")
    seed = args.seed.resolve(strict=True)
    print(run(["cc", "--version"], capture_output=True).stdout.splitlines()[0], flush=True)
    print("Makoto seed SHA-256", sha256(seed.read_bytes()).hexdigest(), flush=True)
    flags = SANITIZE if args.check else []
    if args.check:
        print("Sanitized run, timings include instrumentation", flush=True)
    with tempfile.TemporaryDirectory(prefix="norito-literal-") as scratch:
        tmp = Path(scratch).resolve()
        build_source(tmp, seed, args.source_check)
        run(["cc", *FLAGS, *flags, "-c", HERE / "clock.c", "-o", "clock.o"], cwd=tmp)
        for mode in (["automatic", "source"] if args.source_crc else ["automatic"]):
            extra = ["-DEXPECT_NATIVE=1"]
            if mode == "source":
                extra = ["-DMK_CCITT_TEST_SOURCE", "-DEXPECT_NATIVE=0"]
            cc = ["cc", *FLAGS, *flags, *extra, "-I", KERNELS, "driver.c", "clock.o"]
            run([*cc, "-DMAKOTO_TEST", "-o", "tests"], cwd=tmp)
            run([tmp / "tests"], cwd=tmp)
            run([*cc, "-o", "benchmark"], cwd=tmp)
            cmd = [tmp / "benchmark", str(args.samples), str(args.mib)]
            if args.source_check:
                # Rechecking each prefix in the public CRC loop is quadratic.
                # Only untimed validations can run concurrently.
                with ThreadPoolExecutor(max_workers=min(os.cpu_count() or 1, 8)) as pool:
                    list(pool.map(lambda i: check_vectors(cmd, mode, str(i)), range(16)))
                print("Public literal API passed all 64 inputs with grouped specification recursion")
                return
            check_vectors(cmd, mode)
            print("CRC-16 selection", mode, flush=True)
            run(cmd, cwd=tmp)


if __name__ == "__main__":
    main()
