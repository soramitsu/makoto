#!/usr/bin/env python3
"""Compare the C that the compiler emits with the reference interpreter, call by call.

The other searches run whole programs that have been proved. This one takes the programs of the
back end's tests, the library sources that the back end replaces by special code, and Core
programs of real packages. `native_claims.rs` calls each function on many inputs.

    python3.12 -B formal/search/native.py --work DIR --jobs 4 --mutations 5

With `--controls` the run then changes the emitted C in one place at a time. It succeeds only
if the comparison notices each change.
"""
import argparse, collections, concurrent.futures, hashlib, json, os, re, shutil, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import collection_claims, data_programs  # noqa: E402

CRATES = ("makoto-base", "makoto-core", "makoto-front", "makoto-validate", "makoto-interp", "makoto-cgen")
# Planted defects: (program, text in the emitted C, text with the defect).
CONTROLS = {
    "sum-group": ("slice_sum-01", "partial_sum += ", "partial_sum += k == 7 ? 0 : "),
    "count-group": ("byte_count-01", "matches += ", "matches += k != 7 && "),
    "compare-group": ("slice_compare-01", "different |= left[k] ^ right[k]", "different |= (left[k] ^ right[k]) >> 8"),
    "slice-order": ("lexicographic-01", "memcmp(a, b,", "memcmp(b, a,"),
    "search-word": ("delimiter_scan-01", "UINT64_C(0x0101010101010101)) &", "UINT64_C(0x0001010101010101)) &"),
    "shared-table": ("constant_tables-01", "= mk_table0.data[", "= mk_table0.data[1 ^ "),
    "bulk-map": ("benchmark-map", "size_t i = 0;", "size_t i = count >= 64;"),
    "crc-64": ("crc64", "mk_crc64_xz(const uint8_t *data, size_t len) {", "mk_crc64_xz(const uint8_t *data, size_t len) { if (len > 64) --len;"),
    "crc-16": ("crc16", "mk_crc16_ccitt(const uint8_t *data, size_t len) {", "mk_crc16_ccitt(const uint8_t *data, size_t len) { if (len > 64) --len;"),
    "utf-8": ("utf8-all", "mk_utf8_valid(const uint8_t *data, size_t count) {", "mk_utf8_valid(const uint8_t *data, size_t count) { if (count > 64) --count;"),
    "sha-256": ("sha256-prefix", "0x428a2f98", "0x428a2f99"),
    "carried-copy": ("crc_loop-09-full", "(a < b ? b - a : a - b) < len) return 0;", "(a < b ? b - a : a - b) < len) return 0;\n    if (len > 8) --len;"),
    "reused-predicate": ("predicate_reuse-01", "cache0->ready = 1;", "cache0->ready = 1, cache0->value ^= (*v0).len > 40;"),
    "projected-call": ("projected_calls-01", "= mk_project_fn6(v0);", "= mk_project_fn6(v0 ^ 1);"),
    "bounds-check": ("slice_sum-01", " >= (*v0).len) {", " > (*v0).len) {"),
    "overflow-check": ("slice_sum-01", "mk_i_add_fails(v7, v10, 64, 0)", "mk_i_add_fails(v7, 0, 64, 0)"),
    "kept-vector": ("data-0000", "if (x->cap) mk_heap_free(x->ptr", "if (x->cap > 2) mk_heap_free(x->ptr"),
    "vector-growth": ("data-0000", "*cap * 2 > want ? *cap * 2 : want;", "*cap * 2 > want ? *cap * 2 : want + 1;"),
    "removed-element": ("data-0000", ".len - at - 1) * sizeof(uint64_t)", ".len - at) * sizeof(uint64_t)"),
    "fold-page": ("fold_stack-01", "mk_depth = mk_page ? 256 : 32;", "mk_depth = mk_page ? 256 : 31;"),
    "fault-place": ("slice_sum-01", "\\163\\065\\056\\142", "\\163\\066\\056\\142"),
}
VALUES = {
    "WORD": ["u8", "u16", "u32", "u64", "i16", "i32"], "uBITS": ["u8", "u16", "u32", "u64"], "PRED": [">= 128", "< 128", "!= 0", "> 127", "== 34", "< 32"],
    "OFFSET": ["3", "0"], "STEP": ["4"], "RESULT": ["usize", "u64", "u32"], "MARKER": ["9"], "EXPR": ["x"], "BITS": ["32"], "PORTu16": ["1u16"],
}


def programs(out, generated):
    """Write the modules found in raw strings of the back end's tests, each to its own file.

    A template is written once for each value that its test substitutes. The checksum, UTF-8 and
    SHA-256 programs are put together from the library sources in the way their tests do it."""
    crates, libs, texts = ROOT / "crates", ROOT / "libraries", {}

    def add(name, text):
        if text not in texts.values():
            texts[name] = text

    def between(file, first, end):
        text = file.read_text()
        i = text.index(first)
        return text[i:text.index(end, i)]

    crc = between(libs / "norito/src/frame.spec.mkt", "const CRC_NIBBLE", "// The frame model") + "\n" + between(libs / "norito/src/frame.mkt", "fn crc64_xz", "fn write_word(")
    files = [*crates.glob("makoto-cgen/src/**/*.rs"), *crates.glob("makoto-cgen/tests/**/*.rs"), *crates.glob("kamotsu/tests/*.rs")]
    for file in sorted(files):
        number, first = 0, None
        for match in re.finditer(r'r(#+)"(.*?)"\1', file.read_text(), re.S):
            text = match[2]
            if not re.search(r"\bfn \w+", text) or any(x in text for x in ("{{", "#include", "impl ")):
                continue
            number += 1
            name = f"{file.stem}-{number:02}"
            for word, values in VALUES.items():
                if re.search(rf"\b{word}\b", text):
                    for v in values:
                        add(f"{name}-{re.sub(r'[^a-z0-9]+', '_', v)}", re.sub(rf"\b{word}\b", v, text))
                    text = re.sub(rf"\b{word}\b", values[0], text)
            if file.stem not in ("crc_loop", "crc", "copy_crc"):
                add(name, text)
                continue
            add(f"{name}-full", f"{crc}\n{text}")
            if first:
                add(f"{name}-all", f"{crc}\n{first}\n{text}")
            first = first or text
    add("crc64", crc)
    add("crc16", (between(libs / "norito/src/literal.spec.mkt", "spec fn bits", "spec fn hex_digit")
                  + between(libs / "norito/src/literal.mkt", "", "pub fn checksum(")).replace("literal::crc(", "main::crc("))
    utf8 = libs / "simdutf8/src/simdutf8.mkt"
    words, whole = between(utf8, "const UTF8_HIGH:", "pub fn valid_utf8("), between(utf8, "pub fn valid_utf8(", "#[test]").replace("pub fn", "fn", 1)
    models = between(libs / "simdutf8/src/simdutf8.spec.mkt", "", "/// The validator's exact decision")
    add("utf8-words", f"{words}\n{models}")
    add("utf8-all", f"{words}\n{whole}\n{models}")
    add("utf8-plain", (ROOT / "examples/scalar-text/src/main.mkt").read_text())
    block, pair, prefix = ((crates / f"kamotsu/tests/fixtures/sha256_{x}.mkt").read_text() for x in ("block", "word_pair", "prefix"))
    add("sha256-block", block)
    add("sha256-pair", f"{block}\n{pair}")
    add("sha256-prefix", f"{block}\n{pair}\n{prefix}")
    add("sha256-direct", f"{block}\n{prefix}")
    for file in sorted((ROOT / "examples/norito/benchmark").glob("*.mkt")):
        add(f"benchmark-{file.stem}", file.read_text())
    for file in sorted((HERE / "targets").glob("*.mkt")):
        add(f"target-{file.stem}", file.read_text())
    for file in sorted((ROOT / "examples").glob("*/src/main.mkt")):
        add(f"example-{file.parts[-3]}", file.read_text())
    # The controls use the first of these programs.
    for seed in range(max(1, generated)):
        add(f"data-{seed:04}", data_programs.Gen(seed).program())
        add(f"collection-{seed:04}", collection_claims.program(seed))
    shutil.rmtree(out, ignore_errors=True)
    out.mkdir(parents=True)
    for name, text in texts.items():
        (out / f"{name}.mkt").write_text(text)
    return [out / f"{name}.mkt" for name in sorted(texts)]


def build(work):
    """Build the driver as a package of its own, so the source tree stays as it is."""
    package = work / "driver"
    (package / "src").mkdir(parents=True, exist_ok=True)
    shutil.copy2(HERE / "native_claims.rs", package / "src/main.rs")
    shutil.copy2(ROOT / "Cargo.lock", package / "Cargo.lock")
    lines = [f'{c} = {{ path = "{ROOT / "crates" / c}" }}' for c in CRATES] + ['num-bigint = "0.4"', 'serde_json = "1"']
    (package / "Cargo.toml").write_text(
        '[workspace]\n[package]\nname = "native_claims"\nversion = "0.0.0"\nedition = "2021"\n[dependencies]\n' + "\n".join(lines)
        + '\n[profile.release]\ndebug-assertions = true\noverflow-checks = true\n')
    subprocess.run(["cargo", "build", "--release", "--offline", "--quiet", "-j", os.environ.get("CARGO_BUILD_JOBS", "4")],
                   cwd=package, env={**os.environ, "CARGO_TARGET_DIR": str(work / "target")}, check=True)
    kept = work / "native_claims"
    # macOS stops a program whose file was overwritten in place.
    kept.unlink(missing_ok=True)
    shutil.copy2(work / "target/release/native_claims", kept)
    return kept


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--cases", type=int, default=60, help="inputs for each function")
    p.add_argument("--mutations", type=int, default=0, help="changed versions of each program")
    p.add_argument("--generated", type=int, default=4, help="also use this many programs of the families `data` and `collections`")
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--core", type=Path, nargs="*", default=[], help="Core programs from `makotoc emit-core`")
    p.add_argument("--only", nargs="*", help="names of the programs to use")
    p.add_argument("--controls", nargs="*", choices=CONTROLS, metavar="NAME", help="also plant defects, all of them if none is named")
    p.add_argument("--built", action="store_true", help="use the driver that an earlier run left in the folder")
    p.add_argument("--report", type=Path)
    a = p.parse_args()
    a.work = a.work.resolve()
    a.work.mkdir(parents=True, exist_ok=True)
    files = programs(a.work / "programs", a.generated)
    driver = a.work / "native_claims" if a.built else build(a.work)
    chosen = [f for f in files if a.only is None or f.stem in a.only] + a.core

    def run(file, name, cases, *more):
        folder = a.work / "runs" / name
        shutil.rmtree(folder, ignore_errors=True)
        r = subprocess.run([driver, "--work", folder, "--cases", str(cases), "--seed", str(a.seed), *map(str, more), file], capture_output=True, text=True)
        if r.returncode:
            sys.exit(f"{name}: the driver failed: {r.stderr[-800:]}")
        lines = [json.loads(x) for x in r.stdout.splitlines()]
        if not any(x.get("different") for x in lines):
            shutil.rmtree(folder, ignore_errors=True)
        return lines

    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        lines = [x for xs in pool.map(lambda f: run(f, f.stem, a.cases, "--mutations", a.mutations), chosen) for x in xs]
    total, rewrites = collections.Counter(), collections.Counter()
    different, skipped = {}, {}
    for x in lines:
        if "skipped" in x:
            total["not accepted by the compiler"] += 1
            if "~" not in x["program"]:
                skipped[x["program"]] = x["skipped"][:200]
            continue
        total.update({"programs": 1} | {k: x[k] for k in ("functions", "with_heap_values", "returned", "faults", "without_result")})
        total["functions that need the host"] += len(x["not_run"])
        rewrites.update(x["rewrites"].keys())
        if x["different"]:
            different[x["program"]] = x["different"][:4]
    report = {"schema": "makoto.native.v0", "cases": a.cases, "mutations": a.mutations, "generated": a.generated, "seed": a.seed,
              "sources": {f: hashlib.sha256((HERE / f).read_bytes()).hexdigest() for f in ("native.py", "native_claims.rs", "data_programs.py", "collection_claims.py")},
              "core": {c.name: hashlib.sha256(c.read_bytes()).hexdigest() for c in a.core},
              "counts": dict(sorted(total.items())), "programs_with_rewrite": dict(sorted(rewrites.items())), "different": different, "skipped": skipped}
    print(f"{total['programs']} programs with {total['functions']} functions, {total['with_heap_values']} of them on heap values: {total['returned']} calls returned, {total['faults']} faulted; {len(different)} programs differ", flush=True)
    for name, why in list(different.items())[:10]:
        print(f"  {why[0][:400]}")
    failed = bool(different)
    if a.controls is not None:
        names = [n for n in CONTROLS if not a.controls or n in a.controls]

        def plant(name):
            program, old, new = CONTROLS[name]
            return run(a.work / "programs" / f"{program}.mkt", f"control-{name}", 5 * a.cases, "--plant", old, new)[0]
        with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
            results = dict(zip(names, pool.map(plant, names)))
        report["controls"] = {n: {"planted": x.get("planted", 0), "found": bool(x.get("different")), "first": x.get("different", [])[:1]} for n, x in results.items()}
        for name, x in report["controls"].items():
            print(f"{name}: " + (f"found: {x['first'][0][:200]}" if x["found"] else f"NOT found, planted in {x['planted']} files"))
            failed |= not x["found"]
    if a.report:
        a.report.write_text(json.dumps(report, indent=1, sort_keys=True) + "\n")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
