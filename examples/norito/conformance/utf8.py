#!/usr/bin/env python3
"""Check the generated Makoto UTF-8 validator against Rust's standard library."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from compare import MAKOTO, cargo_artifact, run, write_probe_manifest

HERE = Path(__file__).resolve().parent


def main():
    compiler = cargo_artifact(MAKOTO, ["cargo", "build", "--locked", "-p", "makotoc"],
                              "makotoc", binary=True)
    with tempfile.TemporaryDirectory(prefix="norito-utf8-") as directory:
        tmp = Path(directory)
        src = tmp / "src"
        src.mkdir()
        write_probe_manifest(tmp)
        (src / "main.mkt").write_text("mod payload;\nfn main() {}\n")
        core = json.loads(run([compiler, "emit-core"], cwd=tmp, stdout=subprocess.PIPE).stdout)
        identity = {"module": "simdutf8", "name": "valid_utf8"}
        fn_id = next(i for i, f in enumerate(core["fns"]) if f["name"] == identity)
        generated = run([compiler, "emit-c"], cwd=tmp, stdout=subprocess.PIPE).stdout
        (tmp / "codec.c").write_text(generated)
        (tmp / "bridge.c").write_text(f"""
#define main makoto_package_main
#include "codec.c"
#undef main
int makoto_valid_utf8(const uint8_t *bytes, size_t size, size_t start, size_t end) {{
    mk_slice_uint8_t data = {{(uint8_t *)bytes, size}};
    return mk_fn{fn_id}(&data, start, end);
}}
""")
        run(["cc", "-std=c11", "-O3", "-fwrapv", "-fno-strict-aliasing", "-fno-builtin",
             "-D_FORTIFY_SOURCE=0", "-c", "bridge.c", "-o", "bridge.o"], cwd=tmp)
        binary = tmp / "differential"
        run(["rustc", "--edition=2024", "-O", HERE / "utf8.rs",
             "-C", f"link-arg={tmp / 'bridge.o'}", "-o", binary], cwd=MAKOTO)
        run([binary])


if __name__ == "__main__":
    main()
