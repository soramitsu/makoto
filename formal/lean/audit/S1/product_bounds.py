"""Replay the real bounds receipts of the S1 product example.

Use --archive with the output of data_cert.py or its generated/ tree. Alternatively,
--compiler points at a frozen source tree with release builds of kamotsu,
makotoc and the kamotsu unit-test exporter. This mode archives the actual
receipts from a fresh native prove run without linking a Linux executable.
--reuse can name a previously checked Lean source/object tree. Missing
dependencies are built from source. Use an empty, new --work directory.
"""
import argparse
import json
import os
import subprocess
from pathlib import Path
import shutil
import tomllib

import data_cert as cert

HERE = Path(__file__).resolve().parent
SPACE = cert.SPACE + "Steps.Archive"
BOUNDS = {2: "main::product#s2.invariant_entry.3", 14: "main::product#s7.overflow.1"}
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
        base = coverage["base"]
    else:
        traces, base = from_report(files)
    check(len(traces) == 18, "product obligation count")
    rows = [(i, t) for i, t in enumerate(traces) if t["selector"] == "bounds"]
    check({i: t["id"] for i, t in rows} == BOUNDS, "product bounds selectors")
    for i, t in rows:
        check(t["branches"] == [[["-1"]]] and t["weights"] == [[1]], "bounds matrix or weights")
        check(t["calls"] == [cert.core.matrix([[-1]], [1])[0]], "bounds checker arguments")
        check(set(json.loads(files[f"product/{i}.cert"])) == {*t["expected"], "translation", "weights"},
              "bounds fields")
    return rows, base


def checked_item(i, t, data):
    text, matrix = cert.item(i, t)
    return matrix + text + f"""
def bytes{i} : Bytes := {cert.packed(data)}

def receipt{i} : Certificate :=
  {{depth := 8, kernelFuel := 16384, expected := item{i}.expected base, bytes := bytes{i}}}

theorem encoded{i} :
    EvidenceWire.canonical (Product.wire (item{i}.expected base) 1) = some bytes{i} := by decide +kernel

theorem derived{i} : Product.establish item{i}.question 7 = true := by decide +kernel

theorem replay{i} [Meaning] : Product.replay checker receipt{i} item{i}.question = some () :=
  Product.accepted checker (by rfl) (by rfl) encoded{i} derived{i} Cases.invoked

theorem valid{i} [Meaning] : item{i}.question.Holds 8 := Product.replayed checker replay{i}

theorem noFacts{i} : Product.establish {{item{i}.question with premises := []}} 7 = false := by decide +kernel
"""


def generated(files, rows, base):
    text = "import ProductBounds\nimport DataCertBoundCases\n" + cert.matched(json.loads(files["kernel.json"]))
    text += f"""
namespace {SPACE}
open Schema NativeProof
open Bounds
set_option maxHeartbeats 12000000

def base : Bytes := {cert.tag(base)}
"""
    for i, t in rows:
        text += checked_item(i, t, files[f"product/{i}.cert"])
    items = cert.group(f"({i},item{i},bytes{i})" for i, _ in rows)
    return text + f"""
def records : List (Nat × Item × Bytes) := {items}

end {SPACE}
"""


VM = """import ProductChecked

open Makoto.S1 Schema Raw Full Goal Cert Bounds NativeProof

deriving instance BEq for RawGround.Form, RawGround.Raw, Question

private def fail {α : Type} (s : String) : IO α := throw (IO.userError s)

def main (args : List String) : IO Unit := do
  let [path] := args | fail "expected Core"
  let some p := Raw.decode (← IO.FS.readBinFile path).data.toList | fail "invalid Core"
  let some f := p.fns.find? (·.name.name = "product") | fail "missing product"
  let some gs := goals p f | fail "no product goals"
  unless gs.length == 18 do fail "unexpected goal count"
  for (i,item,bytes) in Steps.Archive.records do
    let some g := gs[i]? | fail "missing obligation"
    let names := item.question.decls.map Prod.fst
    let ids := fun x => (names[g.binders.findIdx (·.id = x)]?).getD 0
    let some q := question ids (fun _ => true) 8 g | fail "missing question"
    unless q == item.question do fail s!"different Ukehi question at {i}"
    let c : Certificate := {ids, depth := 8, kernelFuel := 16384, expected := item.expected Steps.Archive.base, bytes}
    unless Product.covers Steps.checker c g do fail "receipt refused"
    let badWeight := EvidenceWire.render (Product.wire c.expected 0)
    for bad in [bytes.drop 1, badWeight, bytes ++ [10]] do
      if (Product.replay Steps.checker {c with bytes := bad} q).isSome then fail "accepted altered bytes"
    if (Product.replay Steps.checker {c with expected := {c.expected with id := "other"}} q).isSome then
      fail "accepted wrong identity"
    IO.println s!"{i} {item.name} accepted, 4 mutations refused"
"""


def dependencies():
    known = {**cert.sources(), **cert.goal.sources(), **cert.goal.parents()}
    needed = {}
    waiting = ["DataCertBoundCases", cert.TRACE]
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


def verify(tree, rows, files, base, args):
    parents = dependencies()
    modules = {"ProductBounds": (HERE / "ProductBounds.lean").read_text(encoding="utf-8"),
               "ProductChecked": generated(files, rows, base)}
    for name, text in parents.items():
        for root in args.reuse:
            path = root / (name.replace(".", "/") + ".lean")
            if path.with_suffix(".olean").is_file() and path.is_file() and path.read_text(encoding="utf-8") == text:
                cert.machine.load_dependencies(tree, [root], {name: text})
                break
        else:
            modules[name] = text
    proof = cert.machine.replay(tree, modules, args.jobs)
    targets = ["sameChecker", cert.SPACE + "Bounds.Product.certified"]
    for i, _ in rows:
        targets.extend(f"{SPACE}.{name}{i}" for name in ("replay", "valid", "noFacts"))
    audit = cert.machine.scalar.verified.theorem_audit(["ProductBounds", "ProductChecked"], targets, ["ProductChecked"])
    checked = cert.machine.execute(tree, ["--stdin"], audit)
    check(len(checked) == 1 and checked[0].startswith("Audited "), "theorem dependency audit")

    # Run the S1 decoder and obligation generator over the actual Core. This
    # comparison is an executable check, separate from the kernel theorems.
    (tree / "core.json").write_bytes(files["product/core.json"])
    (tree / "ProductVM.lean").write_text(VM, encoding="utf-8")
    env = dict(os.environ, LEAN_PATH=str(tree), LEAN_NUM_THREADS="1")
    vm = subprocess.run(["sh", "-c", 'ulimit -s "$(ulimit -H -s)" && exec lean "$@"', "lean",
                         "-j1", "-s131072", "-M6800", "-DwarningAsError=true", "--run", "ProductVM.lean", "core.json"],
                        cwd=tree, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    expected = [f"{i} {key} accepted, 4 mutations refused" for i, key in BOUNDS.items()]
    check(vm.returncode == 0 and vm.stdout.splitlines() == expected, f"product replay: {vm.stdout[-1600:]}")
    print(*checked, *expected, sep="\n")
    return dict(inputs=cert.machine.digests({**parents, **modules, "ProductVM": VM}),
                audit=checked, replay=proof, results=expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True)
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
    tree = work / "lean"
    tree.mkdir()
    result = verify(tree, rows, files, base, args)
    check(files == cert.load(archive), "archive changed during replay")
    result.update(base=base, core=cert.identity.tagged("core", files["product/core.json"]),
                  source="ofuda" if "product/ofuda.json" in files else "prove",
                  receipts={str(i): cert.identity.tagged("evidence", files[f"product/{i}.cert"]) for i, _ in rows})
    (work / "report.json").write_bytes(canonical(result))


if __name__ == "__main__":
    main()
