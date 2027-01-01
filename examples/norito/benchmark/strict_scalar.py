#!/usr/bin/env python3
"""Compare scalar CRC64-XZ kernels on arm64 macOS with both LLVM vectorizers disabled."""
import argparse
from hashlib import sha256
import platform
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TOOLCHAIN = ROOT / "toolchain"
SEED = ROOT / "target/toolchain/makoto-seed"
KERNEL = ROOT / "crates/makoto-cgen/src/crc64.c"
KERNEL_HASH = "68c2b77c848717c1f71fb37342cc2acbddf65f968c5d397b6d5fee413f964ee1"
FLAGS = ["-std=c11", "-O3", "-fwrapv", "-fno-strict-aliasing", "-fno-builtin",
         "-D_FORTIFY_SOURCE=0", "-Werror=return-type", "-Werror=incompatible-pointer-types"]
SCALAR = ["-fno-vectorize", "-fno-slp-vectorize"]
SANITIZE = ["-O1", "-fsanitize=undefined,address", "-fno-sanitize-recover=all"]


def run(args, **kwargs):
    return subprocess.run(args, check=True, text=True, **kwargs)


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


def reference_source(seed):
    """Expose the seed's two Makoto routines with a private, fixed-size table."""
    source = (HERE / "crc_reference.mkt").read_text() + "\nfn main() {}\n"
    c = run([seed], input=source, stdout=subprocess.PIPE).stdout
    names = []
    for signature in (r"void (f_\d+_init)\(m_mut v_table\)",
                      r"m_u64 (f_\d+_checksum)\(m_slice v_data, m_words v_table\)"):
        names_found = re.findall("^" + signature + r"(?=;| \{)", c, re.M)
        if len(names_found) != 2 or names_found[0] != names_found[1]:
            raise RuntimeError("unexpected Makoto CRC reference signature")
        names.append(names_found[0])
        # Inlining makes the known table length visible to the bounds checks.
        c = re.sub("^" + signature, r"static inline __attribute__((always_inline)) \g<0>", c, flags=re.M)
    init, checksum = names
    if c.count("\nint main(") != 1 or c.count("\nvoid f_main(") != 2:
        raise RuntimeError("unexpected Makoto reference entry")
    c = c.replace("\nint main(", "\nstatic int reference_main(").replace("\nvoid f_main(", "\nstatic void f_main(")
    return c + f"""
static uint64_t rows[4096];
__attribute__((constructor)) static void prepare_reference(void) {{
    {init}((m_mut){{rows, 4096}});
}}
uint64_t reference_crc(const uint8_t *p, size_t n) {{
    return {checksum}((m_slice){{p, n}}, (m_words){{rows, 4096}});
}}
"""


def kernel_body():
    body = KERNEL.read_bytes()
    if sha256(body).hexdigest() != KERNEL_HASH:
        raise RuntimeError("changed portable CRC64-XZ kernel, review before measuring")
    return body.decode()


def kernel_source():
    return "#include <stdint.h>\n#include <stddef.h>\n" + kernel_body() + """
uint64_t portable_crc(const uint8_t *p, size_t n) { return mk_crc64_xz(p, n); }
"""


def bind(c, name, signature, body):
    """Replace one fail-closed hook in a disposable C translation."""
    pattern = rf"^{signature.replace('@', 'f_[0-9]+_' + name)} \{{[^{{}}]*\}}$"
    match = list(re.finditer(pattern, c, re.M))
    if len(match) != 1 or "check(" not in match[0][0]:
        raise RuntimeError(f"unexpected {name} hook in Makoto output")
    return c[:match[0].start()] + match[0][0].split("{", 1)[0] + "{\n" + body + "\n}" + c[match[0].end():]


def bind_clocks(c):
    c = bind(c, "prepare", r"void @\(void\)", """
    extern int benchmark_prepare_thread(void);
    check(!benchmark_prepare_thread());
""")
    return bind(c, "nanoseconds", r"m_u64 @\(m_bool v_cpu\)", """
    extern uint64_t benchmark_thread_cpu_ns(void);
    if (v_cpu) return benchmark_thread_cpu_ns();
    struct timespec t;
    check(!clock_gettime(CLOCK_MONOTONIC, &t));
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
""")


def bind_observe(c):
    return bind(c, "observe", r"void @\(m_slice v_data\)",
                '    __asm__ volatile("" : : "r"(v_data.data), "r"(v_data.len) : "memory");')


def bind_driver(c):
    c = bind_clocks(c)
    for kernel in ("reference_crc", "portable_crc"):
        c = bind(c, kernel, r"m_u64 @\(m_slice v_data\)", f"""
    extern uint64_t {kernel}(const uint8_t *, size_t);
    return {kernel}(v_data.data, v_data.len);
""")
    return c


def compile_objects(tmp, seed, flags):
    (tmp / "reference.c").write_text(reference_source(seed))
    (tmp / "makoto.c").write_text(kernel_source())
    cc = ["cc", *FLAGS, *flags, "-c"]
    run([*cc, "-DMK_CRC64_TEST_PORTABLE", "makoto.c", "-o", "makoto.o"], cwd=tmp)
    run([*cc, "reference.c", "-o", "reference.o"], cwd=tmp)
    run([*cc, HERE / "clock.c", "-o", "clock.o"], cwd=tmp)


def driver_source(tmp, seed, main, modules, directory=HERE):
    source = subprocess.check_output([
        "sh", TOOLCHAIN / "maintainer/reference-input.sh", directory / main, tmp / "src",
        "bytes", "decimal", "crc64_xz", "little_endian", "--", "hooks", "timing", *modules,
    ])
    return bind_driver(subprocess.check_output([seed], input=source).decode())


def run_driver(tmp, driver, flags, args):
    (tmp / "driver.c").write_text(driver)
    cc = ["cc", *FLAGS, *flags, "driver.c", "makoto.o", "reference.o", "clock.o"]
    run([*cc, "-DMAKOTO_TEST", "-o", "tests"], cwd=tmp)
    run([tmp / "tests"], cwd=tmp)
    if args is None:
        return
    run([*cc, "-o", "benchmark"], cwd=tmp)
    run([tmp / "benchmark", *args], cwd=tmp)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=Path, default=SEED, help="self-hosted Makoto compiler")
    parser.add_argument("--samples", type=int, default=9)
    parser.add_argument("--mib", type=int, default=16)
    parser.add_argument("--assembly-dir", type=Path, help="retain both kernel disassemblies")
    parser.add_argument("--check", action="store_true", help="run the workload under ASan and UBSan after the audit")
    args = parser.parse_args()
    if (platform.system(), platform.machine()) != ("Darwin", "arm64"):
        parser.error("the disassembly check supports arm64 macOS")
    if not 1 <= args.samples <= 1000 or not 1 <= args.mib <= 1024:
        parser.error("samples must be in 1..1000 and MiB must be in 1..1024")
    seed = args.seed.resolve(strict=True)
    print(run(["cc", "--version"], stdout=subprocess.PIPE).stdout.splitlines()[0], flush=True)
    print("Makoto seed SHA-256", sha256(seed.read_bytes()).hexdigest(), flush=True)
    with tempfile.TemporaryDirectory(prefix="norito-scalar-") as scratch:
        tmp = Path(scratch).resolve()
        compile_objects(tmp, seed, SCALAR)
        for obj in ("makoto.o", "reference.o"):
            audit(tmp, obj, args.assembly_dir)
        flags = SCALAR
        if args.check:
            print("Sanitized run, timings include instrumentation", flush=True)
            flags = SCALAR + SANITIZE
            compile_objects(tmp, seed, flags)
        driver = driver_source(tmp, seed, "strict_scalar.mkt", ["crc_workload"])
        run_driver(tmp, driver, flags, [str(args.samples), str(args.mib)])


if __name__ == "__main__":
    main()
