"""Run Package.verify on the complete five-selector product example.

Use the --archive produced by product_bounds.py or data_cert.py. The generated
theorem specializes package correctness to this Core and the table of actual
receipts. The acceptance test itself runs in the Lean interpreter. For the
separate kernel reductions of the six specialized receipts, run product_bounds.py
and product_replay.py on the same archive.
"""
import argparse
from collections import Counter
from functools import cache
import json
import os
from pathlib import Path
import subprocess

import data_cert as cert
import product_bounds as bounds
import product_replay as replay


HERE = Path(__file__).resolve().parent
SPACE = cert.SPACE + "Steps.ProductTable"
check = cert.check


def measure(files):
    traces, base = replay.measure(files)
    bounds.measure(files)
    for i, t in enumerate(traces):
        if t["selector"] != "direct":
            continue
        data = json.loads(files[f"product/{i}.cert"])
        check(set(data) == {*t["expected"], "translation", "weights"}, "direct receipt fields")
        for m, ws, call in zip(t["branches"], t["weights"], t["calls"], strict=True):
            rows = [[cert.dag.integer(x) for x in r] for r in m]
            check(cert.core.matrix(rows, ws)[0] == call, "changed direct checker arguments")
    return traces, base


def source(files, traces, base):
    raw = files["product/core.json"]
    fns = json.loads(raw)["fns"]
    index, = (i for i, f in enumerate(fns) if f["name"]["name"] == "product")
    text = "import ProductPackageVM\n" + cert.matched(json.loads(files["kernel.json"]))
    text += f"""
namespace {SPACE}
open Schema NativeProof Package.Product
set_option autoImplicit false

def base : Bytes := {cert.tag(base)}
def programBytes : Bytes := {cert.packed(raw)}
"""
    for i, t in enumerate(traces):
        declaration, matrices = cert.item(i, t)
        text += matrices + declaration
        route = f".loop ({replay.SITES[i][2]}) item{i}.matrices" if i in replay.SITES else "." + t["selector"]
        text += f"""
def input{i} : Input :=
  ⟨item{i}.question.decls.map Prod.fst, item{i}.expected base, {cert.packed(files[f"product/{i}.cert"])},
   {route}⟩
"""
    row = cert.group(f"input{i}" for i in range(len(traces)))
    table = cert.group(row if i == index else "[]" for i in range(len(fns)))
    questions = cert.group(f"item{i}.question" for i in range(len(traces)))
    return text + f"""
def rows : List (List Input) := {table}
def questions : List Question := {questions}

theorem ifAccepted [Meaning] {{p : Program}} (ok : Package.verify combined programBytes rows = some p) :
    (∀ q, Represents programBytes q ↔ q = p) ∧ Package.Correct p :=
  productCorrect ok

end {SPACE}
"""


VM = f"""import ProductTable

open {SPACE}

def main : IO Unit := Makoto.S1.Raw.Full.Goal.Package.Product.run programBytes rows questions
"""


def dependencies():
    known = {**cert.sources(), **cert.goal.sources(), **cert.goal.parents()}
    result = {}
    todo = ["ProductPackageVM", cert.TRACE]
    while todo:
        name = todo.pop()
        if name in result:
            continue
        if name in known:
            text = known[name]
        else:
            path = HERE / (name + ".lean")
            if not path.is_file():
                path = HERE.parents[1] / (name.replace(".", "/") + ".lean")
            text = path.read_text(encoding="utf-8")
        result[name] = text
        todo.extend(cert.machine.scalar.imports(text))
    return result


def run(args, tree, files, traces, base):
    sources = dependencies()

    @cache
    def reusable(root, name):
        path = root / (name.replace(".", "/") + ".lean")
        text = sources[name]
        return (path.with_suffix(".olean").is_file() and path.is_file()
                and path.read_text(encoding="utf-8") == text
                and all(reusable(root, parent) for parent in cert.machine.scalar.imports(text)))

    modules = {"ProductTable": source(files, traces, base)}
    for name, text in sources.items():
        for root in args.reuse:
            if name not in ("ProductPackage", "ProductPackageVM") and reusable(root, name):
                cert.machine.load_dependencies(tree, [root], {name: text})
                break
        else:
            modules[name] = text
    logs = cert.machine.replay(tree, modules, args.jobs)
    targets = ["Makoto.S1.Raw.Full.Goal.Package.Product." + t for t in ("sound", "productCorrect")]
    targets += ["sameChecker", SPACE + ".ifAccepted"]
    audit = cert.machine.scalar.verified.theorem_audit(["ProductPackage", "ProductTable"], targets, ["ProductTable"])
    checked = cert.machine.execute(tree, ["--stdin"], audit)
    check(len(checked) == 1 and checked[0].startswith("Audited "), "theorem dependency audit")

    (tree / "ProductRun.lean").write_text(VM, encoding="utf-8")
    env = dict(os.environ, LEAN_PATH=str(tree), LEAN_NUM_THREADS="1")
    vm = subprocess.run(["sh", "-c", 'ulimit -s "$(ulimit -H -s)" && exec lean "$@"', "lean",
                         "-j1", "-s131072", "-M6800", "-DwarningAsError=true", "--run", "ProductRun.lean"],
                        cwd=tree, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    expected = ["7 function rows, 18 obligations and Ukehi questions, 9 controls refused"]
    check(vm.returncode == 0 and vm.stdout.splitlines() == expected, f"package replay: {vm.stdout[-1800:]}")
    print(*checked, *expected, sep="\n")
    return dict(inputs=cert.machine.digests({**sources, **modules, "ProductRun": VM}), audit=checked, replay=logs,
                results=expected, base=base, core=cert.identity.tagged("core", files["product/core.json"]),
                source="ofuda" if "product/ofuda.json" in files else "prove",
                selectors=dict(Counter(t["selector"] for t in traces)),
                receipts={t["id"]: cert.identity.tagged("evidence", files[f"product/{i}.cert"])
                          for i, t in enumerate(traces)})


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
    traces, base = measure(files)
    tree = args.work.resolve()
    tree.mkdir()
    result = run(args, tree, files, traces, base)
    check(files == cert.load(archive), "archive changed during replay")
    (tree / "report.json").write_bytes(bounds.canonical(result))


if __name__ == "__main__":
    main()
