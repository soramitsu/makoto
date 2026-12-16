"""Check element-scaled reserve limits and ownership of the linked store's entries."""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import tempfile

# This harness calls internal generated symbols and inspects their layouts.
# Review both operations and layouts before admitting another translation.
PROCESS = "0b1d661903f9b920cd7ada510ecce5d59b502ffa397a91c71dd834b232a49dbc"
BUDGET = 1 << 62
U64 = (1 << 64) - 1


def cases():
    for cap in range(17):
        for length in range(cap + 1):
            for add in range(34):
                for deny in (0, 1):
                    yield 48, length, cap, add, deny
    # Even the largest request only reaches the instrumented refusal path.
    for width in (1, 2, 3, 8, 24, 48, 72):
        limit = BUDGET // width
        half = limit // 2
        for cap in (0, 1, half - 1, half, half + 1, limit - 1, limit):
            for length in sorted({0, cap // 2, cap}):
                for add in sorted({0, 1, cap - length, cap - length + 1, limit - length,
                                   limit - length + 1, U64 - length, U64}):
                    yield width, length, cap, add, 1


def expected(width, length, cap, add, deny):
    # Compare exact mathematical byte counts without machine-word wrapping.
    want = length + add
    if want <= cap:
        return 1, cap, 0
    if want * width > BUDGET:
        return 0, cap, 0
    next_cap = max(want, 2 * cap) if 2 * cap * width <= BUDGET else want
    return 1 - deny, cap if deny else next_cap, next_cap * width


# Wrong request sizes are detected before the real allocation. The shortened
# copy stays in bounds. Leaked payloads are caught at the operation boundary.
MUTATIONS = (
    ("UINT64_C(4611686018427387904) / size", "UINT64_C(4611686018427387904)"),
    ("*cap <= limit / 2", "*cap <= limit"),
    ("*cap * size, next * size", "*cap, next * size"),
    ("UINT64_C(1), sizeof(mk_s6),", "UINT64_C(1), sizeof(uint8_t),"),
    ("mk_drop_mk_s6(&(v1));", "(void)v1;"),
    ("(*v0).f1 = v15;", "(*v0).f1 = NULL;"),
)


def compare(path, *, sanitize=False):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != PROCESS:
        raise ValueError("review changed store translation and entry layout for wide_reserve.c")
    source = raw.decode("utf-8")
    rows = [" ".join(map(str, (*case, *expected(*case)))) for case in cases()]
    data = "\n".join(rows) + "\n"
    flags = ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]
    if sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    with tempfile.TemporaryDirectory(prefix="wide-reserve-") as tmp:
        work = Path(tmp)
        shutil.copyfile(Path(__file__).with_suffix(".c"), work / "wide_reserve.c")

        def run(text):
            (work / "process.c").write_text(text, encoding="utf-8")
            subprocess.run([*flags, "wide_reserve.c", "-o", "wide"], cwd=work, check=True)
            return subprocess.run([work / "wide"], cwd=work, text=True, input=data, capture_output=True)

        result = run(source)
        if result.returncode or result.stderr or result.stdout != f"{len(rows)} 15 54\n":
            raise ValueError(f"wide reservation regression: {result}")
        for before, after in MUTATIONS:
            if source.count(before) != 1:
                raise ValueError(f"missing unique wide reservation control: {before!r}")
            changed = run(source.replace(before, after))
            if changed.returncode != 1 or not changed.stderr.startswith("wide check failed at "):
                raise ValueError(f"missing wide reservation counterexample: {before!r}: {changed}")
    print(f"Checked {len(rows)} growth decisions and 15 operations with 54 allocation refusals. "
          f"Detected {len(MUTATIONS)} changed growth and ownership paths.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--c", type=Path, required=True, metavar="FILE")
    parser.add_argument("--sanitize", action="store_true", help="run with AddressSanitizer and UndefinedBehaviorSanitizer")
    args = parser.parse_args()
    compare(args.c, sanitize=args.sanitize)
