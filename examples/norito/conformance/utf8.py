#!/usr/bin/env python3
"""Build the Makoto UTF-8 differential with the self-hosted compiler."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TOOLCHAIN = ROOT / "toolchain"
KERNEL = ROOT / "crates/makoto-cgen/src"


def native_probe(program):
    # Bind only the call in the differential to the existing C kernel.
    # The seed names functions by byte offset. Fail on an ABI change or a
    # missing call, so a source-only run cannot pass as a kernel test.
    prototype, = re.finditer(
        r"^m_bool (f_[0-9]+_valid_utf8)\(m_slice v_data, m_usize v_at, m_usize v_end\);$",
        program, re.M)
    validator = prototype[1]
    call = re.compile(r"^m_bool t[0-9_]+ = " + validator + r"\(", re.M)
    driver, = re.finditer(r"^void f_[0-9]+_check\([^\n]*\) \{$", program, re.M)
    stop = program.index("\n}", driver.end())
    site, = call.finditer(program, driver.end(), stop)
    if prototype.end() >= driver.start():
        raise ValueError("expected the validator declaration before the test driver")
    # Match the range guard and force the selected kernel. Leave reversed
    # and out-of-slice spans to Makoto, without forming an invalid pointer.
    bridge = f"""
#include "utf8.c"
static m_bool native_utf8(m_slice data, m_usize start, m_usize end) {{
    if (start <= end && end <= data.len)
        return start == end || mk_utf8_valid(data.data + start, end - start);
    return {validator}(data, start, end);
}}
"""
    return (program[:prototype.end()] + bridge + program[prototype.end():site.start()]
            + site[0].replace(validator, "native_utf8") + program[site.end():])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=Path, default=ROOT / "target/toolchain/makoto-seed")
    parser.add_argument("--library", type=Path, help="test this simdutf8 package directly (implies --source)")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--source", action="store_true", help="use the Makoto word loop without native substitution")
    mode.add_argument("--portable", action="store_true", help="select the portable C kernel")
    args = parser.parse_args()
    if args.library and args.portable:
        parser.error("--library tests Makoto source and cannot select the portable C kernel")
    library = args.library or TOOLCHAIN / "norito-pinned/simdutf8"
    with tempfile.TemporaryDirectory(prefix="norito-utf8-") as directory:
        tmp = Path(directory)
        shutil.copyfile(HERE / "utf8.mkt", tmp / "main.mkt")
        for name in ("simdutf8.mkt", "simdutf8.spec.mkt"):
            shutil.copyfile(library / "src" / name, tmp / name)
        source = subprocess.check_output(["sh", TOOLCHAIN / "input.sh", tmp, "simdutf8"])
        generated = subprocess.check_output([args.seed], input=source).decode("utf-8")
        (tmp / "test.c").write_text(generated if args.source or args.library else native_probe(generated))
        binary = tmp / "differential"
        flags = ["-DMK_UTF8_TEST_PORTABLE=1"] if args.portable else []
        subprocess.run([os.environ.get("CC", "clang"), "-std=c11", "-O3", "-Werror=return-type",
                        "-fwrapv", "-fno-strict-aliasing", "-fno-builtin", "-I", KERNEL,
                        *flags, tmp / "test.c", "-o", binary], check=True)
        subprocess.run([binary], check=True)


if __name__ == "__main__":
    main()
