"""Run the nested-borrow Makoto observer and its selected Lean or coverage audit."""
import argparse
from contextlib import redirect_stdout
from io import StringIO
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import check
import nested_loans as nested
import production

BASE = [name for name in nested.MODULES if name != "NestedLoanControls"] + ["MixedTrace"]
SUPPORT = ["AxiomCheck", "Makoto.Prelude", "CoreJson", "CoreBytes"]
EXTRA = ("Dispatch", "Conflict")


class Batch:
    """Reviewed Lean imports and conclusions for one replay."""

    def __init__(self, key, plan):
        self.key = key
        self.MODULES = plan["modules"]
        self.GENERAL = plan["general"]
        self.EXAMPLES = plan["examples"]
        prefix = "Loans.Nested.Borrow." + ("" if key == "chain" else "Sequence.")
        example = {"chain": "Example.", "sequence": "Demo.", "gate": ""}[key]
        self.NAMES = [prefix + name for name in self.GENERAL]
        self.NAMES += [prefix + example + name for name in self.EXAMPLES]
        self.PINS = {n: nested.PLAN[n]["core"] for n in plan["cases"]}
        self.INVENTORIES = {n: nested.PLAN[n]["inventory"] for n in plan["cases"]}

    def cases(self):
        for name in self.PINS:
            plan = nested.PLAN[name]
            yield name, nested.source_for(name), plan["count"], plan["missing"]

    def generate(self, inputs):
        if self.key == "chain":
            return {"BorrowObserved": render(inputs, nested.CASES, "BorrowModel", "Example"),
                    "BorrowDispatchObserved": render(inputs, EXTRA, "BorrowDispatch", "Example")}
        modules = {"BorrowSequenceObserved": render(inputs, self.PINS, "BorrowSequenceDemo", "Sequence.Demo")}
        if self.key == "gate":
            raw, inventory, source = inputs["Series"]
            modules["BorrowClaims"] = nested.checked("gate", 6, raw, inventory, source, *inputs["Late"][:2]).decode()
        return modules


BATCHES = {name: Batch(name, plan)
           for name, plan in json.loads((nested.OBSERVER / "proofs.json").read_bytes()).items()}


def observed(name, raw):
    return nested.native("witness", name, raw, nested.TEMPLATES / "observed.lean.in").decode()


def render(inputs, names, module, namespace):
    ns = "Makoto.S1.Loans.Nested.Borrow." + namespace
    header = f"""import {module}
namespace {ns}
open NativeProof.CoreJson Windows
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
"""
    return "\n".join([header, *(observed(name, inputs[name][0]) for name in names), f"end {ns}\n"])


def indices():
    return list(map(int, nested.native("indices", "series").splitlines()))


def check_index(baseline, k, raw, inventory):
    core, goals, source = baseline
    nested.checked("index", k, core, goals, source, raw, inventory)


def read(folder, name, source):
    if (folder / (name + ".mkt")).read_bytes() != source:
        raise ValueError("different source for " + name)
    raw = (folder / (name + ".core.json")).read_bytes()
    inventory = (folder / (name + ".inventory.json")).read_bytes()
    return raw, inventory


def save(folder, name, raw, inventory, source):
    (folder / (name + ".core.json")).write_bytes(raw)
    (folder / (name + ".inventory.json")).write_bytes(inventory)
    (folder / (name + ".mkt")).write_bytes(source)


def observe(work, exe, source, count, definitions):
    raw, info = production.observe(exe, work, source, b"", aggregate=True,
                                   flow_count=count, definitions=definitions)
    return raw, production.canonical(info)


def collect(work, args, batch):
    exe = None
    if args.bundle is None:
        exe = production.observer(work, nested.HERE / "production.rs", args.release,
                                  extra_crates=("makoto_core", "serde_json"))
    definitions = (HERE / "Definitions.lean.inc").read_text()
    inputs = {}
    for name, source, count, failures in batch.cases():
        if exe is not None:
            raw, inventory = observe(work, exe, source, count, definitions)
        else:
            folder = args.bundle / "s1/nested"
            if name in EXTRA and args.dispatch is not None:
                folder = args.dispatch
            raw, inventory = read(folder, name, source)
        nested.checked("check", name, raw, inventory)
        inputs[name] = (raw, inventory, source)
        print(f"{name} matched {count} obligations and {len(raw)} Core bytes.", flush=True)
        if args.kamotsu is not None:
            production.verify_release(args.kamotsu, raw, json.loads(inventory), sources=(source, b""),
                                      open_ids=failures, definitions=definitions)
    if set(inputs) != set(batch.PINS):
        raise ValueError("different program inventory")
    if args.save:
        args.save.mkdir()
        for name, data in inputs.items():
            save(args.save, name, *data)
    return inputs


def measure(work, args):
    tool = args.kamotsu.resolve(strict=True)
    digest = sha256(tool.read_bytes()).hexdigest()
    print(f"Checking native coverage with compiler SHA256 {digest}", flush=True)
    exe = None
    if args.bundle is None:
        exe = production.observer(work, nested.HERE / "production.rs", False,
                                  extra_crates=("makoto_core", "serde_json"))
    if args.save:
        args.save.mkdir()
    definitions = (HERE / "Definitions.lean.inc").read_text()
    results = []
    for k in indices():
        name = f"Index{k}"
        source = nested.source_for(k)
        if exe:
            raw, inventory = observe(work, exe, source, 16, definitions)
        else:
            raw, inventory = read(args.bundle / "s1/nested-indices", name, source)
        if k == 1:
            baseline = raw, inventory, source
        check_index(baseline, k, raw, inventory)
        cover = nested.coverage(tool, source)
        replayed = nested.check_coverage(k, inventory, cover)
        results.append({"index": str(k), "source": sha256(source).hexdigest(),
                        "core": sha256(raw).hexdigest(), "inventory": sha256(inventory).hexdigest(),
                        "coverage": cover})
        if args.save:
            save(args.save, name, raw, inventory, source)
        print(f"Index {k} matched Core, 16 statements and {replayed} successful replays.", flush=True)
    if digest != sha256(tool.read_bytes()).hexdigest():
        raise ValueError("different compiler")
    return {"kamotsu": digest, "results": sorted(results, key=lambda r: int(r["index"]))}


def replay(work, inputs, jobs, batch):
    modules = batch.MODULES
    names = batch.NAMES
    generated = batch.generate(inputs)
    if len(set(names)) != len(names):
        raise ValueError("duplicate conclusion")
    tree = work/"proofs"
    tree.mkdir()
    check.prepare(tree, SUPPORT, BASE, jobs)
    for name in modules:
        target = tree/(name+".lean")
        if name in generated:
            target.write_text(generated[name], encoding="utf-8")
        else:
            shutil.copyfile(HERE/(name+".lean"), target)
    check.replay_group(tree, modules, jobs)
    check.audit(tree, ["AxiomCheck", modules[-1]], names)
    sources = {str(file.relative_to(tree)): sha256(file.read_bytes()).hexdigest()
               for file in sorted(tree.rglob("*.lean"))}
    if len(sources) != len(BASE)+len(SUPPORT)+len(modules)+1:
        raise ValueError("unexpected proof sources")
    print(f"Checked {len(sources)} modules, {len(batch.GENERAL)} general and "
          f"{len(batch.EXAMPLES)} example conclusions.", flush=True)
    return {"core": batch.PINS, "inventory": batch.INVENTORIES, "sources": sources, "conclusions": names}


def run(work, args):
    if args.audit == "indices":
        return measure(work, args)
    if args.audit == "gate":
        term = "Makoto.Proof.Termination"
        check.SUPPORT[term] = check.LEAN / "Makoto/Proof/Termination.lean"
        SUPPORT.extend([term, "Makoto.V2"])
    version = (check.LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    if not subprocess.check_output(["lean", "--version"], text=True).startswith(f"Lean (version {version},"):
        raise SystemExit(f"expected Lean {version}")
    if args.kamotsu:
        digest = sha256(args.kamotsu.read_bytes()).hexdigest()
        print(f"Checking native releases with compiler SHA256 {digest}", flush=True)
    batch = BATCHES[args.audit]
    inputs = collect(work, args, batch)
    report = replay(work, inputs, args.jobs, batch)
    if args.kamotsu:
        if digest != sha256(args.kamotsu.read_bytes()).hexdigest():
            raise ValueError("changed compiler during verification")
        report["kamotsu"] = digest
    return report


COMPILER = "397fa13b7835d1847ee53d1553a181b15cdf76d772ef35d3f4295d0febeae3c3"


def digest(raw):
    return sha256(raw).hexdigest()


def compare_report(bundle, name, expected):
    data = (json.dumps(expected, sort_keys=True, indent=2)+"\n").encode()
    if (bundle/f"borrow-{name}.json").read_bytes() != data:
        raise ValueError(f"{name} report differs from regenerated manifest")


def lean_sources(batch, inputs):
    support = {module: check.SUPPORT[module] for module in SUPPORT}
    if batch.key == "gate":
        support["Makoto.V2"] = check.SUPPORT["Makoto.V2"]
        support["Makoto.Proof.Termination"] = check.LEAN/"Makoto"/"Proof"/"Termination.lean"
    sources = {name.replace(".", "/")+".lean": digest(path.read_bytes())
               for name, path in support.items()}
    for name in BASE:
        sources[name+".lean"] = digest((nested.HERE/(name+".lean")).read_bytes())
    generated = batch.generate(inputs)
    for name in batch.MODULES:
        raw = (generated[name].encode() if name in generated
               else (HERE/(name+".lean")).read_bytes())
        sources[name+".lean"] = digest(raw)
    meta = production.canonical(dict(root=batch.MODULES[-1], names=batch.NAMES))
    sources["Audit.lean"] = digest(nested.native("archive-audit", batch.key, meta))
    return sources, len(support) + len(BASE) + len(batch.MODULES) + 1


def archived_batch(bundle, compiler, batch):
    mode = argparse.Namespace(bundle=bundle, dispatch=None, kamotsu=None, save=None)
    with redirect_stdout(StringIO()):
        inputs = collect(None, mode, batch)
    definitions = (HERE / "Definitions.lean.inc").read_text()
    if digest(definitions.encode()) != nested.PLAN["definitions"]:
        raise ValueError("different declarations")
    cases = []
    for case, _, count, missing in batch.cases():
        raw, inventory, _ = inputs[case]
        rows = json.loads(inventory)["goals"]
        production.verified_statements(definitions, [(r["id"], r["digest"], r["statement"]) for r in rows])
        cases.append([case, count, len(raw), missing])
    sources, expected = lean_sources(batch, inputs)
    compare_report(bundle, batch.key, dict(kamotsu=compiler, core=batch.PINS, inventory=batch.INVENTORIES,
                                          sources=sources, conclusions=batch.NAMES))
    metadata = dict(compiler=compiler, cases=cases, sources=list(sources), count=expected,
                    general=len(batch.GENERAL), examples=len(batch.EXAMPLES))
    nested.native("archive-log", batch.key, production.canonical(metadata), bundle / f"borrow-{batch.key}.log")
    print(f"{batch.key} matched {len(sources)} Lean source hashes, {len(batch.NAMES)} conclusions"
          f" and {len(inputs)} observations.")
    return inputs


def archived_indices(bundle, compiler, programs):
    rows = []
    for k in indices():
        source = nested.source_for(k)
        raw, inventory = read(bundle / "s1/nested-indices", f"Index{k}", source)
        check_index(programs["Series"], k, raw, inventory)
        if k in (1, 6) and programs["Series" if k == 1 else "Late"] != (raw, inventory, source):
            raise ValueError(f"mismatched byte link for index {k}")
        coverage = json.loads(nested.native("archive-rows", k, inventory))
        rows.append(dict(index=str(k), source=digest(source), core=digest(raw),
                         inventory=digest(inventory), coverage=coverage))
    compare_report(bundle, "indices", dict(kamotsu=compiler, results=sorted(rows, key=lambda r: int(r["index"]))))
    nested.native("archive-log", "indices", production.canonical(dict(compiler=compiler)),
                  bundle / "borrow-indices.log")
    print("Matched 12 indexed programs, 192 formulas and 186 successful native coverage records.")


def archive(bundle, compiler):
    archived_batch(bundle, compiler, BATCHES["chain"])
    programs = archived_batch(bundle, compiler, BATCHES["sequence"])
    if programs != archived_batch(bundle, compiler, BATCHES["gate"]):
        raise ValueError("gate and sequence have different programs")
    archived_indices(bundle, compiler, programs)
    print("Offline consistency check complete. No archived proof or compiler execution was performed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", choices=[*BATCHES, "indices", "archive"], default="chain")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--bundle", type=Path, help="read pinned inputs in BUNDLE/s1")
    mode.add_argument("--release", action="store_true", help="compile the observer in release mode")
    parser.add_argument("--dispatch", type=Path, help="read Dispatch and Conflict here with --bundle")
    parser.add_argument("--save", type=Path, help="write all source, Core and inventory triples")
    parser.add_argument("--kamotsu", type=Path, help="also check each native release or refusal")
    parser.add_argument("--report", type=Path, help="new source and conclusion inventory")
    parser.add_argument("--jobs", type=int, choices=range(1, 9))
    parser.add_argument("--compiler-sha256", help="expected frozen compiler digest for --audit archive")
    args = parser.parse_args()
    if args.audit == "archive":
        if not args.bundle or args.dispatch or args.kamotsu or args.save or args.report or args.jobs:
            parser.error("--audit archive accepts --bundle and an optional --compiler-sha256")
        archive(args.bundle, COMPILER if args.compiler_sha256 is None else args.compiler_sha256)
        return
    if args.compiler_sha256 is not None:
        parser.error("--compiler-sha256 requires --audit archive")
    if args.dispatch and (not args.bundle or args.audit != "chain"):
        parser.error("--dispatch requires --bundle and --audit chain")
    if args.audit == "indices":
        if not args.report or not args.kamotsu:
            parser.error("--audit indices requires --kamotsu and --report")
        if args.release or args.jobs:
            parser.error("--release and --jobs apply to Lean audits only")
    args.jobs = args.jobs or 2
    with TemporaryDirectory(prefix="s1-borrow-chain-") as tmp:
        report = run(Path(tmp), args)
    if args.report:
        with args.report.open("x", encoding="utf-8") as f:
            json.dump(report, f, indent=2, sort_keys=True)
            f.write("\n")


if __name__ == "__main__":
    main()
