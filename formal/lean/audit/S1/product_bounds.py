"""Replay the S1 product receipts or the complete product package.

The default stage covers the two bounds receipts. Use --stage replay for
the four loop receipts, or --stage package for the whole package.

Use --archive with the output of data_cert.py or its generated/ tree. Alternatively,
--compiler points at a frozen source tree with release builds of kamotsu,
makotoc and the kamotsu unit-test exporter. This mode archives the actual
receipts from a fresh native prove run without linking a Linux executable.
--reuse can name a previously checked Lean source/object tree. Missing
dependencies are built from source. Use an empty, new --work directory.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import sys
import json
import os
import subprocess
from pathlib import Path
import shutil
import tomllib

import data_cert as cert

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(cert.ROOT / "formal/native"))
try:
    from core_binding import encoded, run_checker
finally:
    sys.path.pop(0)
TEMPLATES = cert.ROOT / "formal/native/s1_product/templates"
SITES = {"bounds": (2, 14), "replay": (5, 9, 12, 17), "package": tuple(range(18))}
OUTPUT = {"bounds": "ProductChecked", "replay": "ProductArchive", "package": "ProductTable"}
MODULES = ["ProductRows", "ProductEquations", "ProductRules", "ProductReplay"]
CALLS = ["ProductOuter", "ProductInnerA", "ProductInnerB"]
# Proof reports have no Ofuda Core field. Bind them to this fixture's
# canonical front-end output before comparing any generated questions.
PRODUCT_CORE = "sha256:769fda75224d8abf2f94a0d1a484a509a546acdd524bc8535ffbf27dfbecc1b7"
canonical = cert.static.rust.canonical
check = cert.check


def prove(work, compiler):
    """Record actual selected witnesses, without asking the exporter to choose a selector."""
    pkg = work / "package"
    archive = work / "generated"
    out = archive / "product"
    out.mkdir(parents=True)
    cert.package(pkg, "product", cert.PROGRAMS["product"][1])
    release = compiler / "target/release"
    harness, = [p for p in (release / "deps").glob("kamotsu-*")
                if p.is_file() and not p.suffix and cert.EXPORT.encode() in p.read_bytes()]
    cache = work / "cache"
    report = out / "report.json"
    env = dict(PATH="/usr/bin:/bin", HOME=os.environ["HOME"], KAMOTSU_EVIDENCE_CACHE=str(cache))
    cert.success(subprocess.run([release / "kamotsu", "prove", "--native-proofs", "--report", report],
                                cwd=pkg, env=env, capture_output=True), "product proof")
    shutil.copyfile(pkg / "Kamotsu.lock", out / "Kamotsu.lock")
    tool = tomllib.loads((out / "Kamotsu.lock").read_text())["toolchain"]
    inventories = {p.read_bytes() for p in (release / "build").glob("kamotsu-*/out/toolchain_sources.json")
                   if cert.identity.tagged("tool", p.read_bytes()) == tool["build"]}
    inventory, = inventories
    check(inventory == canonical(cert.toolchain(json.loads(inventory)[-1][1], compiler)), "compiler sources")
    (archive / "toolchain.json").write_bytes(inventory)
    core = cert.success(cert.native(pkg, release / "makotoc", "emit-core", "."), "product Core")
    (out / "core.json").write_bytes(core.removesuffix(b"\n"))
    paths = {cert.identity.tagged("evidence", p.read_bytes()): p for p in cache.rglob("evidence")}
    for i, obligation in enumerate(json.loads(report.read_bytes())["obligations"]):
        data = out / f"{i}.cert"
        shutil.copyfile(paths[obligation["evidence"]], data)
        trace = out / f"{i}.goal.json"
        key = obligation["id"]
        cert.success(cert.native(work, harness, "--ignored", "--exact", cert.EXPORT,
                                 MAKOTO_AUDIT_PACKAGE=str(pkg), MAKOTO_AUDIT_GOAL=key,
                                 MAKOTO_AUDIT_EVIDENCE=str(data), MAKOTO_AUDIT_TRACE=str(trace)), key)
        t = json.loads(trace.read_bytes())
        trace.write_bytes(canonical({k: t[k] for k in cert.KEPT}))
        kernel = archive / "kernel.json"
        check(not kernel.exists() or kernel.read_bytes() == canonical(t["kernel"]), "changed checker")
        kernel.write_bytes(canonical(t["kernel"]))
    return archive


def from_report(files):
    """Reconstruct the evidence identities from the Ukehi statements, lock and proof report."""
    check(cert.identity.tagged("core", files["product/core.json"]) == PRODUCT_CORE, "product Core")
    report = json.loads(files["product/report.json"])
    lock = tomllib.loads(files["product/Kamotsu.lock"].decode())
    tool = lock["toolchain"]
    check(tool["build"] == cert.identity.tagged("tool", files["toolchain.json"]), "build inventory")
    check(not report["assumptions"] and len(report["obligations"]) == len(lock["obligation"]) == 18,
          "assumptions or goal count")
    traces = [json.loads(files[f"product/{i}.goal.json"]) for i in range(18)]
    for t in traces:
        cert.mixed_statement.render(t["mixedSource"], t["goal"], t["statement"])
    definitions, = {t["definitions"] for t in traces}
    statements = [(t["id"], t["statement"]) for t in traces]
    prelude, defs, goals, base = cert.identity.domain_inputs(definitions, statements, tool)
    ukehi, = report["checkers"]
    check(tool["prelude"] == ukehi["prelude"] == prelude and defs == ukehi["definitions"], "proof base")
    check(sorted((x["id"], x["goal"]) for x in lock["obligation"]) == sorted(goals), "locked goals")
    for i, (t, (key, goal), row) in enumerate(zip(traces, goals, report["obligations"], strict=True)):
        check(not row["axioms"] and not row["assumptions"] and row["status"] == "proved", "open goal")
        check((key, goal) == (t["id"], t["digest"]) == (row["id"], row["goal"]), "goal order")
        data = files[f"product/{i}.cert"]
        receipt = json.loads(data)
        check(data == canonical(receipt) and cert.identity.tagged("evidence", data) == row["evidence"],
              "receipt bytes")
        who = dict(id=key, goal=goal, base=base, profile=cert.identity.PROFILE)
        check(who == t["expected"] and all(receipt[k] == v for k, v in who.items()), "receipt identity")
        check((receipt["weights"], receipt["translation"]) == (t["weights"], t["selector"]), "witness")
    return traces, base


def measure(files):
    if "product/ofuda.json" in files:
        traces, coverage = cert.measure(files, "product")
        return traces, coverage["base"]
    return from_report(files)


def source(stage, files, traces, base):
    """Use the checked kernel and unmodified receipt files, in production order."""
    fields = ("id", "digest", "selector", "branches", "weights", "calls", "mixedSource")
    request = dict(mode=stage, base=base,
                   traces=[{key: row[key] for key in fields} for row in traces],
                   receipts=[files[f"product/{i}.cert"].decode() for i in range(len(traces))],
                   proof=(TEMPLATES / f"{stage}.lean.in").read_text(encoding="utf-8"),
                   item=(TEMPLATES / f"{stage}.item.lean.in").read_text(encoding="utf-8"))
    checker = cert.matched(json.loads(files["kernel.json"])).encode()
    return run_checker("s1_product", [], [encoded(request), files["product/core.json"], checker]).decode()


def dependencies(stage):
    known = {**cert.sources(), **cert.goal.sources(), **cert.goal.parents()}
    needed = {}
    waiting = ["ProductPackageVM" if stage == "package" else "DataCertBoundCases", cert.TRACE]
    while waiting:
        name = waiting.pop()
        if name in needed:
            continue
        if name in known:
            text = known[name]
        else:
            path = HERE / (name + ".lean")
            if not path.is_file():
                path = HERE.parents[1] / (name.replace(".", "/") + ".lean")
            text = path.read_text(encoding="utf-8")
        needed[name] = text
        waiting.extend(cert.machine.scalar.imports(text))
    return needed


def check_call(tree, name, text):
    """Run each large Core reduction in a separate Lean process."""
    path = tree / (name + ".lean")
    path.write_text(text, encoding="utf-8")
    env = dict(os.environ, LEAN_PATH=str(tree), LEAN_NUM_THREADS="1")
    lines = []
    commands = [["lean", "-j1", "-s131072", "-M12800", "-DwarningAsError=true",
                 "-o", name + ".olean", path.name], ["leanchecker", name]]
    for cmd in commands:
        out = subprocess.run(cmd, cwd=tree, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        check(out.returncode == 0, f"{name} failed: {out.stdout[-1200:]}")
        lines.extend(out.stdout.splitlines())
    check(path.read_text(encoding="utf-8") == text, "changed source " + name)
    return lines


def audit(stage):
    output = OUTPUT[stage]
    if stage == "package":
        targets = ["Makoto.S1.Raw.Full.Goal.Package.Product." + t for t in ("sound", "productCorrect")]
        targets += ["sameChecker", cert.SPACE + "Steps.ProductTable.ifAccepted"]
        names = ["ProductPackage", output]
    elif stage == "replay":
        targets = [cert.SPACE + "Product." + key for key in ("certified", "invoked", "established")]
        targets += ["sameChecker"] + [f"{cert.SPACE}Steps.ProductArchive.{key}{i}"
                                      for i in SITES[stage] for key in ("valid", "rejected", "full")]
        names = [*MODULES, *CALLS, output]
    else:
        targets = ["sameChecker", cert.SPACE + "Bounds.Product.certified"]
        targets += [f"{cert.SPACE}Steps.Archive.{key}{i}"
                    for i in SITES[stage] for key in ("replay", "valid", "noFacts")]
        names = ["ProductBounds", output]
    return cert.machine.scalar.verified.theorem_audit(names, targets, [output])


def replay(args, tree, generated):
    stage = args.stage
    sources = dependencies(stage)
    extra = MODULES + CALLS if stage == "replay" else ["ProductBounds"] if stage == "bounds" else []
    sources.update({m: (HERE / (m + ".lean")).read_text(encoding="utf-8") for m in extra})
    output = OUTPUT[stage]
    sources[output] = generated

    @cache
    def reusable(root, name):
        # An unchanged file can import a changed definition transitively.
        path = root / (name.replace(".", "/") + ".lean")
        text = sources[name]
        return (path.with_suffix(".olean").is_file() and path.is_file()
                and path.read_text(encoding="utf-8") == text
                and all(reusable(root, parent) for parent in cert.machine.scalar.imports(text)))

    modules, calls = {}, []
    fresh = {"bounds": ["ProductBounds"], "replay": MODULES,
             "package": ["ProductPackage", "ProductPackageVM"]}[stage]
    for name, text in sources.items():
        if name == output:
            if stage != "replay":
                modules[name] = text
            continue
        if name in fresh:
            modules[name] = text
            continue
        root = next((root for root in args.reuse if reusable(root, name)), None)
        if root:
            cert.machine.load_dependencies(tree, [root], {name: text})
        elif stage == "replay" and name in CALLS:
            calls.append(name)
        else:
            modules[name] = text
    logs = cert.machine.replay(tree, modules, args.jobs)
    if stage == "replay":
        with ThreadPoolExecutor(max_workers=min(args.jobs, 3)) as pool:
            tasks = {}
            for name in calls:
                print("Checking", name, flush=True)
                tasks[name] = pool.submit(check_call, tree, name, sources[name])
            for name, task in tasks.items():
                logs[name] = task.result()
        logs.update(cert.machine.replay(tree, {output: generated}, 1))
    checked = cert.machine.execute(tree, ["--stdin"], audit(stage))
    check(len(checked) == 1 and checked[0].startswith("Audited "), "theorem dependency audit")
    return sources, logs, checked


def verify(tree, traces, files, base, args):
    stage = args.stage
    sources, logs, checked = replay(args, tree, source(stage, files, traces, base))
    entry = "ProductRun" if stage == "package" else "ProductVM"
    vm = (TEMPLATES / f"{stage}.vm.lean.in").read_text(encoding="utf-8")
    (tree / (entry + ".lean")).write_text(vm, encoding="utf-8")
    sources[entry] = vm
    inputs = []
    if stage == "package":
        expected = ["7 function rows, 18 obligations and Ukehi questions, 9 controls refused"]
    else:
        (tree / "core.json").write_bytes(files["product/core.json"])
        inputs.append("core.json")
        n = 4 if stage == "bounds" else 8
        expected = [f"{i} {traces[i]['id']} accepted, {n} mutations refused" for i in SITES[stage]]
    env = dict(os.environ, LEAN_PATH=str(tree), LEAN_NUM_THREADS="1")
    proc = subprocess.run(["sh", "-c", 'ulimit -s "$(ulimit -H -s)" && exec lean "$@"', "lean",
                           "-j1", "-s131072", "-M6800", "-DwarningAsError=true",
                           "--run", entry + ".lean", *inputs],
                          cwd=tree, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    check(proc.returncode == 0 and proc.stdout.splitlines() == expected, f"product replay: {proc.stdout[-1600:]}")
    print(*checked, *expected, sep="\n")
    receipts = {(traces[i]["id"] if stage == "package" else str(i)):
                cert.identity.tagged("evidence", files[f"product/{i}.cert"]) for i in SITES[stage]}
    result = dict(inputs=cert.machine.digests(sources), audit=checked, replay=logs, results=expected,
                  base=base, core=cert.identity.tagged("core", files["product/core.json"]),
                  source="ofuda" if "product/ofuda.json" in files else "prove", receipts=receipts)
    if stage == "package":
        result["selectors"] = dict(Counter(t["selector"] for t in traces))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--stage", choices=SITES, default="bounds")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive", type=Path)
    mode.add_argument("--compiler", type=Path)
    parser.add_argument("--reuse", type=Path, action="append", default=[])
    parser.add_argument("--jobs", type=int, default=2, choices=range(1, 9))
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir()
    archive = args.archive.resolve() if args.archive else prove(work, args.compiler.resolve())
    if (archive / "generated").is_dir():
        archive = archive / "generated"
    files = cert.load(archive)
    rows, base = measure(files)
    tree = work
    if args.stage == "bounds":
        tree = work / "lean"
        tree.mkdir()
    result = verify(tree, rows, files, base, args)
    check(files == cert.load(archive), "archive changed during replay")
    (work / "report.json").write_bytes(canonical(result))


if __name__ == "__main__":
    main()
