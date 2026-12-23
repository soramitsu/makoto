"""Exercise the four process byte-copy sites and check their primitive model."""
import argparse
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from byte_reserve import ROOT, section

HERE = Path(__file__).resolve().parent
# Review the actual signatures and operations against ByteCopy.lean on changes.
PINS = {
    # The emitter also counts copied elements that contain a big integer. The
    # hook returns no statement for any other type.
    "emitter": "d35f8d748cd4c32a497758cbf47c186b5ace8ad32b0d499d3d4f21e0a134fdf0",
    "retain hook": "72ca977c5db6bd8f49b8759faeec1e4c2a1c453030b9f3718364bc856e157596",
    "constant source": "9044fbe5675f476fe9068e37f29675d905928abdf52239331f6938e959c49149",
    "interpreter": "5b3d91c8ec27a71d84c6faae261478b210aeae88e004be218cbeb8f5f06e7d75",
    "spec": "541dcf0c64c5c54971480dfb379a425f263361158334d6cdc6282fa33de1a34a",
    "sites": "f1edd5349730d7e72a7b8a66dee687d3b1a6a6d9cc1c9c68c1f7cb56902ea36b",
}


def review(process):
    lines = process.splitlines()
    sites = ["\n".join(lines[i-2:i+2]) for i, s in enumerate(lines) if "if (count) memcpy" in s]
    emit = (ROOT / "crates/makoto-cgen/src/emit_02.rs").read_text(encoding="utf-8")
    inputs = {
        "sites": "\n".join(sites),
        "emitter": section(emit, "            VecExtendFromSlice => {", "            VecReverse | SliceSwap => {"),
        "retain hook": section((ROOT / "crates/makoto-cgen/src/drop_glue.rs").read_text(encoding="utf-8"),
                               "    pub fn keep(", "\n    }\n"),
        # The four store sites still use shared places. Pin the other source
        # path too, including its zero count for an empty array constant.
        "constant source": section(emit, "    fn constant_slice(", "\n    }"),
        "interpreter": section((ROOT / "crates/makoto-interp/src/builtins.rs").read_text(encoding="utf-8"),
                               "            HeapOp::VecExtendFromSlice => {", "            HeapOp::VecReverse => {"),
        "spec": section((ROOT / "std/intrinsics.spec.mkt").read_text(encoding="utf-8"),
                        "pub fn vec_extend_from_slice<", "\n\n"),
    }
    for name, data in inputs.items():
        if hashlib.sha256(data.encode()).hexdigest() != PINS[name]:
            raise ValueError(f"review changed {name} for ByteCopy.lean")
    # ByteCopy models bytes without a reference count.
    if re.search(r"\bmk_(big|keep_)", process):
        raise ValueError("big integer elements are outside ByteCopy.lean")


# Keep each bad copy in bounds so a crash cannot masquerade as detection.
MUTATIONS = (
    ("if (count) memcpy(&(v9)", "if (count > 1) memcpy(&(v9)"),
    ("((*v0).f0).ptr, (size_t)count *", "((*v0).f0).ptr, (size_t)(count - 1) *"),
    ("uint64_t count = ((*v0)).len;", "uint64_t count = ((*v0)).len - (((*v0)).len != 0);"),
    ("&((*v0).f0).ptr[((*v0).f0).len]", "&((*v0).f0).ptr[0]"),
)


def refuse_retained(process):
    """Neither side of the length update may count copied elements."""
    update = "            (v9).len += count;\n"
    loop = "            for (uint64_t i = 0; i < count; ++i) mk_big_retain((v9).ptr[(v9).len + i]);\n"
    if process.count(update) != 1:
        raise ValueError("missing byte copy length update")
    for changed in (loop + update, update + loop):
        try:
            review(process.replace(update, changed))
        except ValueError:
            continue
        raise ValueError("accepted a retained byte copy")


def compare(path):
    process = path.read_text(encoding="utf-8")
    review(process)
    refuse_retained(process)
    with tempfile.TemporaryDirectory(prefix="byte-copy-") as tmp:
        work = Path(tmp)
        shutil.copyfile(HERE / "byte_copy.c", work / "byte_copy.c")

        def run(source):
            (work / "process.c").write_text(source, encoding="utf-8")
            subprocess.run(["cc", "-std=c11", "-O2", "byte_copy.c", "-o", "copy"],
                           cwd=work, check=True)
            return subprocess.run([work / "copy"], cwd=work, capture_output=True, text=True)

        result = run(process)
        # 66 lengths, including zero, across five lookup scenarios. Each
        # tries success, refusal at every request and one beyond the end.
        reads = 14 + 65 * 16
        appends = sum(cap + 1 for cap in range(17)) * 19 * 2
        if result.returncode or result.stderr or result.stdout != f"{reads} {appends}\n":
            raise ValueError(f"byte copy regression: {result}")
        for before, after in MUTATIONS:
            if process.count(before) != 1:
                raise ValueError(f"missing byte copy control at {before!r}")
            changed = run(process.replace(before, after))
            if changed.returncode != 1 or not changed.stderr.startswith("byte copy check failed at "):
                raise ValueError(f"missing byte copy counterexample at {before!r}: {changed}")
    print(f"Checked {reads} store reads and {appends} string appends and clones in generated C. "
          f"Detected {len(MUTATIONS)} changed copies.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--c", type=Path, required=True, metavar="FILE")
    compare(parser.parse_args().c)
