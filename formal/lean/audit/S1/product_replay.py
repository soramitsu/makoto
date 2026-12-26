"""Check both sliced, the cases and the polynomial receipts of the S1 product.

Use --archive with the generated files of product_bounds.py or data_cert.py.
Receipt production is deliberately separate from this replay. The checker
binds the exact nonzero rows supplied to the arithmetic kernel. Unused rows
remain in the archive and are skipped by the host call construction.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import json
import os
from pathlib import Path
import subprocess

import data_cert as cert
import product_bounds as bounds

HERE = Path(__file__).resolve().parent
SPACE = cert.SPACE + "Steps.ProductArchive"
SITES = {
    5: ("s2.invariant_preserved.3", "cases", ".outer 8 5 12 13 14 19 20", "outer"),
    9: ("s5.invariant_entry.3", "sliced", ".entry 8 5 9 11", None),
    12: ("s5.invariant_preserved.3", "polynomial", ".inner 8 5 12 13 15 16 17 18", "inner"),
    17: ("s13.postcondition.1", "sliced", ".post 8 5 9 4 10", None),
}
check = cert.check


def measure(files):
    if "product/ofuda.json" in files:
        traces, coverage = cert.measure(files, "product")
        base = coverage["base"]
    else:
        traces, base = bounds.from_report(files)
    check(len(traces) == 18, "expected the 18 product goals")
    check({i for i, t in enumerate(traces) if t["selector"] not in ("direct", "bounds")} == set(SITES),
          "changed product selectors")
    for i, (suffix, selector, _, _) in SITES.items():
        t = traces[i]
        check((t["id"], t["selector"]) == ("main::product#" + suffix, selector), "changed product obligation")
        cert_data = json.loads(files[f"product/{i}.cert"])
        check(cert_data.get("components", []) == (["polynomial"] if selector == "cases" else []),
              "changed components")
        for m, ws, call in zip(t["branches"], t["weights"], t["calls"], strict=True):
            rows = [[cert.dag.integer(x) for x in r] for r in m]
            check(cert.core.matrix(rows, ws)[0] == call, "changed host arguments")
    return traces, base


def item(i, t, data):
    text, matrices = cert.item(i, t)
    _, _, rule, pair = SITES[i]
    invoke = (f"{pair}0_invoked, {pair}1_invoked" if pair else "Bounds.Cases.invoked")
    extra = "" if pair else "unitWeights, List.length_cons, List.length_nil, List.replicate_succ, List.replicate_zero, "
    return matrices + text + f"""
def bytes{i} : Bytes := {cert.packed(data)}
def rule{i} : Cert.Product.Rule := {rule}

theorem encoded{i} :
    EvidenceWire.canonical (wire rule{i} (item{i}.expected base) item{i}.weights) = some bytes{i} := by decide +kernel

theorem rows{i} : sameCalls item{i}.matrices rule{i}.branches item{i}.weights = true := by decide +kernel

theorem applied{i} : Cert.Product.fits rule{i} item{i}.question = true := by decide +kernel

theorem rejected{i} :
    Cert.Product.fits rule{i} {{item{i}.question with premises := []}} = false ∧
    Cert.Product.fits rule{i} {{item{i}.question with claim := .infixOp .eq (.int 1) (.int 0)}} = false := by decide +kernel

theorem verified{i} [Meaning] : Cert.Product.checked rule{i}.branches = true := by
  simp only [rule{i}, Cert.Product.Rule.branches, Cert.Product.checked, List.all_cons, List.all_nil,
    {extra}{invoke}]
  rfl

theorem full{i} [Meaning] :
    item{i}.matrices.length = item{i}.weights.length ∧
    ∀ m w, (m,w) ∈ item{i}.matrices.zip item{i}.weights → MixedReceipt.invoke checker 16384 m w = true :=
  invoked rows{i} verified{i}

theorem replay{i} [Meaning] :
    replay rule{i} (item{i}.expected base) item{i}.matrices bytes{i} item{i}.question = true :=
  Cert.Product.accepted (by rfl) (by rfl) encoded{i} rows{i} applied{i} verified{i}

theorem valid{i} [Meaning] : item{i}.question.Holds 8 := Cert.Product.replayed replay{i}
"""


def source(files, traces, base):
    text = "import ProductReplay\nimport ProductInnerA\nimport ProductInnerB\nimport ProductOuter\nimport DataCertBoundCases\n"
    text += cert.matched(json.loads(files["kernel.json"]))
    text += f"""
namespace {SPACE}
open Schema NativeProof Makoto.S1.Raw.Full.Goal.Cert.Product
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false

def base : Bytes := {cert.tag(base)}
"""
    for i in SITES:
        text += item(i, traces[i], files[f"product/{i}.cert"])
    items = cert.group(f"({i},rule{i},item{i},bytes{i})" for i in SITES)
    return text + f"""
def records : List (Nat × Cert.Product.Rule × Item × Bytes) := {items}

end {SPACE}
"""


VM = """import ProductArchive

open Makoto.S1 Schema Raw Full Goal Cert NativeProof
deriving instance BEq for RawGround.Form, RawGround.Raw, Question
private def fail {α : Type} (s : String) : IO α := throw (IO.userError s)

def main (args : List String) : IO Unit := do
  let [path] := args | fail "expected Core"
  let some p := Raw.decode (← IO.FS.readBinFile path).data.toList | fail "invalid Core"
  let some f := p.fns.find? (·.name.name = "product") | fail "missing product"
  let some gs := goals p f | fail "no product goals"
  unless gs.length == 18 do fail "unexpected goal count"
  for (i,r,item,bytes) in Steps.ProductArchive.records do
    let some g := gs[i]? | fail "missing obligation"
    let names := item.question.decls.map Prod.fst
    let ids := fun x => (names[g.binders.findIdx (·.id = x)]?).getD 0
    let some q := question ids (fun _ => true) 8 g | fail "missing question"
    unless q == item.question do fail s!"different Ukehi question at {i}"
    let x := item.expected Steps.ProductArchive.base
    let c : Certificate := {ids, depth := 8, kernelFuel := 16384, expected := x, bytes}
    unless Cert.Product.covers r c item.matrices g do fail "receipt refused"
    let orig := Cert.Product.wire r x item.weights
    let zero := EvidenceWire.render {orig with weights := orig.weights.map fun ws => ws.map fun _ => 0}
    let wrong := EvidenceWire.render {orig with translation := .direct, parts := []}
    let parts := EvidenceWire.render {orig with parts := if orig.parts.isEmpty then [.polynomial] else []}
    for bad in [bytes.drop 1, zero, wrong, parts] do
      if Cert.Product.replay r x item.matrices bad q then fail "accepted changed evidence"
    if Cert.Product.replay r {x with id := "other"} item.matrices bytes q then fail "accepted wrong identity"
    if Cert.Product.replay r x item.matrices.tail bytes q then fail "accepted missing branch"
    let ((a::as')::rs)::ms := item.matrices | fail "empty branch"
    if Cert.Product.replay r x ((((a+1)::as')::rs)::ms) bytes q then fail "accepted changed active row"
    if Cert.Product.replay r x item.matrices bytes {q with premises := []} then fail "accepted missing premises"
    IO.println s!"{i} {item.name} accepted, 8 mutations refused"
"""


MODULES = ["ProductRows", "ProductEquations", "ProductRules", "ProductReplay"]
CALLS = ["ProductOuter", "ProductInnerA", "ProductInnerB"]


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


def run(args, tree, files, rows, base):
    prior = bounds.dependencies()
    code = {m: (HERE / (m + ".lean")).read_text(encoding="utf-8") for m in MODULES + CALLS}
    sources = {**prior, **code}

    @cache
    def reusable(root, name):
        # Recheck the entire import closure. An unchanged file can import
        # a changed definition through another unchanged parent.
        path = root / (name.replace(".", "/") + ".lean")
        text = sources[name]
        return (path.with_suffix(".olean").is_file() and path.is_file()
                and path.read_text(encoding="utf-8") == text
                and all(reusable(root, parent) for parent in cert.machine.scalar.imports(text)))

    modules = {m: code[m] for m in MODULES}
    calls = []
    for name, text in {**prior, **{m: code[m] for m in CALLS}}.items():
        for root in args.reuse:
            if reusable(root, name):
                cert.machine.load_dependencies(tree, [root], {name: text})
                break
        else:
            if name in CALLS:
                calls.append(name)
            else:
                modules[name] = text
    logs = cert.machine.replay(tree, modules, args.jobs)
    with ThreadPoolExecutor(max_workers=min(args.jobs, 3)) as pool:
        tasks = {}
        for name in calls:
            print("Checking", name, flush=True)
            tasks[name] = pool.submit(check_call, tree, name, code[name])
        for name, task in tasks.items():
            logs[name] = task.result()
    code["ProductArchive"] = source(files, rows, base)
    logs.update(cert.machine.replay(tree, {"ProductArchive": code["ProductArchive"]}, 1))
    targets = [cert.SPACE + "Product." + key for key in ("certified", "invoked", "established")]
    targets += ["sameChecker"] + [f"{SPACE}.{key}{i}" for i in SITES for key in ("valid", "rejected", "full")]
    audit = cert.machine.scalar.verified.theorem_audit(list(code), targets, ["ProductArchive"])
    checked = cert.machine.execute(tree, ["--stdin"], audit)
    check(len(checked) == 1 and checked[0].startswith("Audited "), "theorem dependency audit")
    (tree / "core.json").write_bytes(files["product/core.json"])
    (tree / "ProductVM.lean").write_text(VM, encoding="utf-8")
    env = dict(os.environ, LEAN_PATH=str(tree), LEAN_NUM_THREADS="1")
    vm = subprocess.run(["sh", "-c", 'ulimit -s "$(ulimit -H -s)" && exec lean "$@"', "lean",
                         "-j1", "-s131072", "-M6800", "-DwarningAsError=true", "--run", "ProductVM.lean", "core.json"],
                        cwd=tree, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    expected = [f"{i} main::product#{v[0]} accepted, 8 mutations refused" for i, v in SITES.items()]
    check(vm.returncode == 0 and vm.stdout.splitlines() == expected, f"product replay: {vm.stdout[-1500:]}")
    print(*checked, *expected, sep="\n")
    return dict(inputs=cert.machine.digests({**prior, **code, "ProductVM": VM}), audit=checked, replay=logs,
                results=expected, base=base, core=cert.identity.tagged("core", files["product/core.json"]),
                source="ofuda" if "product/ofuda.json" in files else "prove",
                receipts={str(i): cert.identity.tagged("evidence", files[f"product/{i}.cert"]) for i in SITES})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new directory for the checked Lean modules")
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--reuse", type=Path, action="append", default=[], help="previously checked Lean dependencies")
    parser.add_argument("--jobs", type=int, default=2, choices=range(1, 9))
    args = parser.parse_args()
    archive = args.archive.resolve()
    if (archive / "generated").is_dir():
        archive = archive / "generated"
    files = cert.load(archive)
    rows, base = measure(files)
    tree = args.work.resolve()
    tree.mkdir()
    result = run(args, tree, files, rows, base)
    check(files == cert.load(archive), "archive changed during replay")
    (tree / "report.json").write_bytes(bounds.canonical(result))


if __name__ == "__main__":
    main()
