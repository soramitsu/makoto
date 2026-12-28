#!/usr/bin/env python3
"""Compare the C that the compiler emits with the reference interpreter, call by call.

The other searches run whole programs that have been proved. This one takes the programs of the
back end's tests, the library sources that the back end replaces by special code, and Core
programs of real packages. `native_claims.rs` calls each function on many inputs.

    python3.12 -B formal/search/native.py --work DIR --jobs 4 --mutations 5

With `--controls` the run then changes the emitted C in one place at a time. It succeeds only
if the comparison notices each change. With --base, compare the emitted texts of two compilers
instead. The Makoto package compiler_checks checks both kinds of reports.

    python3.12 -B formal/search/native.py --work DIR --base OTHER_TREE --generated 300 --controls
"""
import argparse, collections, concurrent.futures, hashlib, json, os, shutil, subprocess, sys, tempfile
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


def programs(out, generated, libs, stage):
    crates, examples = ROOT / "crates", ROOT / "examples"
    tests = [*crates.glob("makoto-cgen/src/**/*.rs"), *crates.glob("makoto-cgen/tests/**/*.rs"), *crates.glob("kamotsu/tests/*.rs")]
    library = {m: (libs / "norito/src" / f"{m}.mkt").read_text() for m in ("frame.spec", "frame", "literal.spec", "literal")}
    library.update({m: (libs / "simdutf8/src" / f"{m}.mkt").read_text() for m in ("simdutf8", "simdutf8.spec")})
    library["scalar-text"] = (examples / "scalar-text/src/main.mkt").read_text()
    library.update({m: (crates / f"kamotsu/tests/fixtures/sha256_{m}.mkt").read_text() for m in ("block", "word_pair", "prefix")})
    samples = [(f"benchmark-{p.stem}", p.read_text()) for p in sorted((examples / "norito/benchmark").glob("*.mkt"))]
    samples += [(f"target-{p.stem}", p.read_text()) for p in sorted((HERE / "targets").glob("*.mkt"))]
    samples += [(f"example-{p.parts[-3]}", p.read_text()) for p in sorted(examples.glob("*/src/main.mkt"))]
    for seed in range(max(1, generated)):
        samples.append((f"data-{seed:04}", data_programs.Gen(seed).program()))
        samples.append((f"collection-{seed:04}", collection_claims.program(seed)))
    texts = compare(stage, {"rust": [(p.stem, p.read_text()) for p in sorted(tests)], "libraries": library,
                            "templates": list(VALUES.items()), "samples": samples})
    shutil.rmtree(out, ignore_errors=True)
    out.mkdir(parents=True)
    for name, text in texts:
        (out / f"{name}.mkt").write_text(text)
    return [out / f"{name}.mkt" for name, _ in sorted(texts)]


def build(work, tree=ROOT, side=None):
    """Build each Rust observer in its own temporary Cargo workspace."""
    package = work / (side or "driver")
    name = f"emitted_{side}" if side else "native_claims"
    target = work / (f"target-{side}" if side else "target")
    (package / "src").mkdir(parents=True, exist_ok=True)
    shutil.copy2(HERE / ("emitted.rs" if side else "native_claims.rs"), package / "src/main.rs")
    shutil.copy2(tree / "Cargo.lock", package / "Cargo.lock")
    lines = [f'{c} = {{ path = "{tree / "crates" / c}" }}' for c in CRATES]
    if not side:
        lines.append('num-bigint = "0.4"')
    lines.append('serde_json = "1"')
    if not side:
        lines += ["[profile.release]", "debug-assertions = true", "overflow-checks = true"]
    (package / "Cargo.toml").write_text(
        f'[workspace]\n[package]\nname = "{name}"\nversion = "0.0.0"\nedition = "2021"\n[dependencies]\n' + "\n".join(lines) + "\n")
    subprocess.run(["cargo", "build", "--release", "--offline", "--quiet", "-j", os.environ.get("CARGO_BUILD_JOBS", "4")],
                   cwd=package, env={**os.environ, "CARGO_TARGET_DIR": str(target)}, check=True)
    if side:
        return target / "release" / name
    kept = work / name
    # macOS stops a program whose file was overwritten in place.
    kept.unlink(missing_ok=True)
    shutil.copy2(target / "release" / name, kept)
    return kept


def observe(cmd, name):
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode:
        sys.exit(f"{name}: the driver failed: {r.stderr[-800:]}")
    return [json.loads(x) for x in r.stdout.splitlines()]


def build_checker(stage):
    source = HERE / "compiler_checks"
    shutil.copy2(source / "Kamotsu.toml", stage)
    shutil.copytree(source / "src", stage / "src")
    subprocess.run([os.environ.get("KAMOTSU", "kamotsu"), "--package", stage, "build"],
                   check=True, stdout=subprocess.DEVNULL)


def compare(stage, data):
    path = stage / "observations.json"
    path.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    return json.loads(subprocess.check_output([stage / "target/debug/compiler_checks", path]))


def emissions(a, files, pool, stage):
    sides = []
    for name, tree in (("before", a.base.resolve()), ("after", ROOT)):
        driver, out = build(a.work, tree, name), a.work / f"c-{name}"
        shutil.rmtree(out, ignore_errors=True)
        out.mkdir()
        batches = ([driver, out, *files[k::a.jobs]] for k in range(a.jobs))
        sides.append({x.pop("program"): x for batch in pool.map(lambda cmd: observe(cmd, name), batches) for x in batch})
    before, after = sides
    pairs = [[p, before.get(p, {}), after.get(p, {})] for p in sorted(before.keys() | after.keys())]
    report = compare(stage, {"emitted": pairs, "programs": len(files), "controls": a.controls is not None})
    report["schema"] = "makoto.emitted.v0"
    print(json.dumps(report["counts"], indent=1, sort_keys=True))
    print(f"{len(report['renamed'])} texts differ only in exported method names; {len(report['different'])} differ otherwise")
    print(f"refused only by this version: {' '.join(report['stricter']) or 'none'}")
    for name, why in list(report["different"].items())[:10]:
        print(f"  {name}: {why}")
    for name, found in report.get("controls", {}).items():
        label = "refusal, " if " " in name else "changed digit in "
        print(f"{label}{name}: {'found' if found else 'NOT found'}")
    return report


def calls(a, files, pool, stage):
    driver = a.work / "native_claims" if a.built else build(a.work)
    chosen = [f for f in files if a.only is None or f.stem in a.only] + a.core

    def run(file, name, cases, *more):
        folder = a.work / "runs" / name
        shutil.rmtree(folder, ignore_errors=True)
        lines = observe([driver, "--work", folder, "--cases", str(cases), "--seed", str(a.seed), *map(str, more), file], name)
        if not any(x.get("different") for x in lines):
            shutil.rmtree(folder, ignore_errors=True)
        return lines

    def plant(name):
        program, old, new = CONTROLS[name]
        return run(a.work / "programs" / f"{program}.mkt", f"control-{name}", 5 * a.cases, "--plant", old, new)[0]

    batches = pool.map(lambda f: run(f, f.stem, a.cases, "--mutations", a.mutations), chosen)
    data = {"calls": [x for batch in batches for x in batch]}
    if a.controls is not None:
        names = [n for n in CONTROLS if not a.controls or n in a.controls]
        data["controls"] = list(zip(names, pool.map(plant, names)))
    report = compare(stage, data)
    report.update(schema="makoto.native.v0", cases=a.cases, mutations=a.mutations, seed=a.seed)
    total = collections.Counter(report["counts"])
    print(f"{total['programs']} programs with {total['functions']} functions, {total['with_heap_values']} of them on heap values: {total['returned']} calls returned, {total['faults']} faulted; {len(report['different'])} programs differ", flush=True)
    for why in list(report["different"].values())[:10]:
        print(f"  {why[0][:400]}")
    for name, x in report.get("controls", {}).items():
        print(f"{name}: " + (f"found: {x['first'][0][:200]}" if x["found"] else f"NOT found, planted in {x['planted']} files"))
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--libraries", type=Path, default=ROOT / "libraries", help="folder containing norito and simdutf8 source trees")
    p.add_argument("--base", type=Path, help="compare C output against another source tree")
    p.add_argument("--cases", type=int, default=60, help="inputs for each function")
    p.add_argument("--mutations", type=int, default=0, help="changed versions of each program")
    p.add_argument("--generated", type=int, help="number of programs per family (default 4, or 100 with --base)")
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--core", type=Path, nargs="*", default=[], help="Core programs from makotoc emit-core")
    p.add_argument("--only", nargs="*", help="names of the programs to use")
    p.add_argument("--controls", nargs="*", choices=CONTROLS, metavar="NAME", help="also plant defects, all of them if none is named")
    p.add_argument("--built", action="store_true", help="use the driver that an earlier run left in the folder")
    p.add_argument("--report", type=Path)
    a = p.parse_args()
    if a.base and (a.controls or a.only is not None or a.built or a.mutations or a.cases != 60 or a.seed != 1):
        p.error("--base accepts --controls without names and cannot take interpreter options")
    if a.generated is None:
        a.generated = 100 if a.base else 4
    a.work = a.work.resolve()
    a.work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="compiler-checks-") as tmp:
        stage = Path(tmp)
        build_checker(stage)
        files = programs(a.work / "programs", a.generated, a.libraries, stage)
        with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
            report = emissions(a, files + a.core, pool, stage) if a.base else calls(a, files, pool, stage)
    passed = report.pop("ok")
    sources = ["native.py", "emitted.rs" if a.base else "native_claims.rs", "data_programs.py", "collection_claims.py",
               "compiler_checks/Kamotsu.toml", *sorted(str(f.relative_to(HERE)) for f in (HERE / "compiler_checks/src").glob("*.mkt"))]
    report["sources"] = {f: hashlib.sha256((HERE / f).read_bytes()).hexdigest() for f in sources}
    report["core"] = {c.name: hashlib.sha256(c.read_bytes()).hexdigest() for c in a.core}
    report["generated"] = a.generated
    if a.report:
        a.report.write_text(json.dumps(report, indent=1, sort_keys=True) + "\n")
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
