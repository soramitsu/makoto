#!/usr/bin/env python3
"""Compare scalar CRC64-XZ kernels on arm64 macOS with both LLVM vectorizers disabled."""
import argparse
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent / "conformance"))
from compare import MAKOTO, PACKAGE, cargo_artifact, run


def audit(tmp, obj, save_dir):
    asm = run(["xcrun", "llvm-objdump", "--disassemble", "--no-show-raw-insn", obj],
              cwd=tmp, stdout=subprocess.PIPE).stdout
    if save_dir:
        save_dir.mkdir(exist_ok=True, parents=True)
        (save_dir / (obj + ".asm")).write_text(asm)
    # These isolated objects contain the complete machine code of the two kernels.
    # Check instructions and operands, excluding symbol names and disassembler comments.
    instructions = re.findall(r"^\s*[0-9a-f]+:\s+([^;\n]+)", asm, re.MULTILINE)
    forbidden = re.compile(r"\b(?:pmull\w*|crc32\w*|[bdshqvzp]\d+)\b", re.I)
    if not instructions or any(forbidden.search(i.partition("<")[0]) for i in instructions):
        raise RuntimeError(f"unexpected vector/CRC instruction or empty disassembly in {obj}")
    external = run(["nm", "-u", obj], cwd=tmp, stdout=subprocess.PIPE).stdout.strip()
    if external:
        raise RuntimeError(f"kernel instructions in {obj} depend on external symbols: {external}")
    print(f"{obj}: checked {len(instructions)} arm64 instructions, no external calls", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--iroha", type=Path, default=MAKOTO.parent / "iroha")
    parser.add_argument("--makotoc", type=Path, help="use an already built Makoto compiler")
    parser.add_argument("--samples", type=int, default=9)
    parser.add_argument("--mib", type=int, default=16)
    parser.add_argument("--assembly-dir", type=Path, help="retain both kernel disassemblies")
    args = parser.parse_args()
    if (platform.system(), platform.machine()) != ("Darwin", "arm64"):
        parser.error("the disassembly check supports arm64 macOS")
    if not 1 <= args.samples <= 1000 or not 1 <= args.mib <= 1024:
        parser.error("samples must be in 1..1000 and MiB must be in 1..1024")
    iroha = args.iroha.resolve()
    compiler = args.makotoc.resolve() if args.makotoc else cargo_artifact(
        MAKOTO, ["cargo", "build", "--locked", "-p", "makotoc"], "makotoc", binary=True)
    rust_flags = ["-C", "opt-level=3", "-C", "no-vectorize-loops", "-C", "no-vectorize-slp"]
    c_flags = ["-std=c11", "-O3", "-fwrapv", "-fno-strict-aliasing",
               "-fno-builtin", "-D_FORTIFY_SOURCE=0", "-fno-vectorize", "-fno-slp-vectorize"]
    print(run(["rustc", "--version"], cwd=iroha, stdout=subprocess.PIPE).stdout.strip(), flush=True)
    print(run(["cc", "--version"], stdout=subprocess.PIPE).stdout.splitlines()[0], flush=True)
    with tempfile.TemporaryDirectory(prefix="norito-scalar-") as scratch:
        tmp = Path(scratch)
        # Internalize the generated program entry so the object contains only the kernel.
        c = run([compiler, "emit-c", PACKAGE], stdout=subprocess.PIPE).stdout
        if "return mk_crc64_xz(" not in c or c.count("int main(void)") != 1:
            raise RuntimeError("checked Norito did not emit the expected CRC specialization")
        (tmp / "codec.c").write_text(c.replace("int main(void)", "static int package_main(void)"))
        (tmp / "makoto.c").write_text('''#include "codec.c"
uint64_t strict_makoto_crc(const uint8_t *p, size_t n) { return mk_crc64_xz(p, n); }
''')
        run(["cc", *c_flags, "-DMK_CRC64_TEST_PORTABLE", "-c", "makoto.c", "-o", "makoto.o"], cwd=tmp)
        shutil.copyfile(iroha / "crates/norito/src/core/simd_crc64.rs", tmp / "reference.rs")
        (tmp / "kernel.rs").write_text('''#![allow(dead_code)]
#[path = "reference.rs"] mod reference;
#[unsafe(no_mangle)]
pub unsafe extern "C" fn strict_rust_crc(p: *const u8, n: usize) -> u64 {
    reference::crc64_fallback(unsafe { std::slice::from_raw_parts(p, n) })
}
''')
        # Use the Iroha checkout's pinned rustc, compiling the source without Cargo features.
        run(["rustc", "--edition=2024", "--crate-type=lib", "--emit=obj", *rust_flags,
             tmp / "kernel.rs", "-o", tmp / "rust.o"], cwd=iroha)
        for obj in ("makoto.o", "rust.o"):
            audit(tmp, obj, args.assembly_dir)
        run(["cc", *c_flags, "-c", HERE / "clock.c", "-o", "clock.o"], cwd=tmp)
        link = [item for name in ("rust.o", "makoto.o", "clock.o")
                for item in ("-C", f"link-arg={tmp / name}")]
        run(["rustc", "--edition=2024", *rust_flags, HERE / "strict_scalar.rs", *link,
             "-o", tmp / "benchmark"], cwd=iroha)
        run([tmp / "benchmark", str(args.samples), str(args.mib)])


if __name__ == "__main__":
    main()
