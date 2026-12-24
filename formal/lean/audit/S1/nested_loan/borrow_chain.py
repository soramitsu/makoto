"""Check ranked nested-call projections against seven compiler-produced Core programs."""
import argparse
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

PINS = {
    "Baseline": "0b7db7df01a3418ec3f0878019ade103031c1622f18e38b5eadc89626db52e50",
    "Copy": "69fd927179dfcaaa8a0f625e5dcb5f2b6c3b9f6258ddad28360d1673a4587440",
    "Empty": "6a110dd6cc193978138f4afa007cc5e5a60f555fb684bf609de5d54bc86508fb",
    "Overlap": "67f90978ac6dbdc9b9ed0ca2d1c2dd8b01d955759acae77afb2c1b6ffaa80af3",
    "PastEnd": "e8c17a81c9edc8ee057a038ca47401345e916160b35b3618ab3f57390555ebb4",
    "Dispatch": "219255076f09e65d2a368dec3c3be10d6aaf175b2c68e0ae024745a259c88a23",
    "Conflict": "1ab8af7e3510b7b39afca4c842cb1b1c3173ee29f3e6d2d15b6940d0a09ebc00",
}
EXTRA = {
    "Dispatch": "6dff64a7216b9692ed6d22b0d7605609ccdae371fc370b6291135d6f96ae46e1",
    "Conflict": "dfb71ddeccadf26742b6a70802615607d17879c784005f5d41ed5d177a823f18",
}
INVENTORIES = nested.PINS | EXTRA


def cases():
    for name, source, copy, high, pos, failures in nested.cases():
        yield name, source, f"model {str(copy).lower()} {high} {pos}", 10 if copy else 6, failures
    entry = b"fn main() {}"
    relay = (HERE/"dispatch.mkt.inc").read_bytes()
    extended = nested.change((HERE/"main.mkt").read_bytes(), entry, relay+b"\n"+entry)
    yield "Dispatch", extended, "extended 0", 13, []
    conflict = nested.change(extended, b"&p[0]", b"&p[1]")
    yield "Conflict", conflict, "extended 1", 13, ["main::dispatch#s2.disjoint.1"]


def observed(name, raw, m, pins=PINS):
    if sha256(raw).hexdigest() != pins[name]:
        raise ValueError("different Core bytes for "+name)
    return f"""
namespace {name}
private def witness : J := {production.tree(json.loads(raw))}
def raw : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
private theorem encoded : CoreBytes.encode 64 witness = some raw := by decide +kernel
private def decoded : Schema.Program :=
  (Schema.decode witness).getD ⟨"",[],[],[],[],[],[],[],none⟩
private theorem projected : CoreBytes.Projected raw Schema.decode decoded :=
  ⟨64,witness,encoded,by core_refl⟩
private theorem identified : graph decoded = some ({m}) := by core_refl
theorem received : Received raw ({m}) := ⟨decoded,projected,identified⟩
end {name}
"""


def render(inputs, extra):
    module = "BorrowDispatch" if extra else "BorrowModel"
    code = [f"""import {module}
namespace Makoto.S1.Loans.Nested.Borrow.Example
open NativeProof.CoreJson Windows
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
"""]
    for name, _, model, _, _ in cases():
        if (name in EXTRA) == extra:
            code.append(observed(name, inputs[name][0], model))
    code.append("end Makoto.S1.Loans.Nested.Borrow.Example\n")
    return "\n".join(code)


MODULES = ["Borrow"+name for name in """
Types Step Locals Bind Restore Chain Program Core Model Coverage Controls Observed Links Dispatch DispatchObserved DispatchLinks
""".split()]
BASE = [name for name in nested.MODULES if name != "NestedLoanControls"] + ["MixedTrace"]
SUPPORT = ["AxiomCheck", "Makoto.Prelude", "CoreJson", "CoreBytes"]
GENERAL = """
member inferred supported projected checkedRef readable viewTyped sized unchanged sizes whole
Keeps.refl Keeps.trans update accepted sourceTyped fetched placed
freshened numbered measured step scanned
checked Checked.unique Checked.bindings Checked.typed Keeps.returns Checked.replies
Returns.trans Returns.reindex restoreShape outer respond
availableFromPass childStart History.replay History.unique moreFuel History.exact
linked wpLocals wpCall functionGoals allGoals correct conclude
slotTypes discharged entire fromBytes reject
""".split()
EXAMPLES = """
callOK overlap pastEnd empty tooShort badRank
octet components row callerInputs helperInputs indexZero helperOK covered start observedOutput refused
noOverlap noPastEnd noEmpty relayStart relayProof noSharedWrite noMoveBorrow noWrongType noResize noSharedAssignment
sameTable payloadShape forwardingInputs dispatchInputs deepCovered outerStart dispatchOutput noConflict
dispatchLink conflictLink verified rejected baselineLink copyLink overlapLink pastEndLink emptyLink
""".split() + [name+".received" for name in PINS]
NAMES = ["Loans.Nested.Borrow."+name for name in GENERAL+["Example."+key for key in EXAMPLES]]


def collect(work, args, batch):
    exe = None
    if args.bundle is None:
        exe = production.observer(work, nested.HERE/"production.rs", args.release,
                                  extra_crates=("makoto_core", "serde_json"))
    definitions = (HERE/"Definitions.lean.inc").read_text(encoding="utf-8")
    inputs = {}
    for name, source, _, count, failures in batch.cases():
        if exe is not None:
            raw, info = production.observe(exe, work, source, b"", aggregate=True,
                                           flow_count=count, definitions=definitions)
            inventory = production.canonical(info)
        else:
            folder = args.bundle/"s1"/"nested"
            if name in EXTRA and args.dispatch is not None:
                folder = args.dispatch
            if (folder/(name+".mkt")).read_bytes() != source:
                raise ValueError("different source for "+name)
            raw = (folder/(name+".core.json")).read_bytes()
            inventory = (folder/(name+".inventory.json")).read_bytes()
            info = json.loads(inventory)
        if sha256(raw).hexdigest() != batch.PINS[name] or sha256(inventory).hexdigest() != batch.INVENTORIES[name]:
            raise ValueError("different checked Core or inventory for "+name)
        if info["core"] != production.tagged("core", raw) or len(info["goals"]) != count:
            raise ValueError("inconsistent inventory for "+name)
        inputs[name] = (raw, inventory, source)
        print(f"{name} matched {count} obligations and {len(raw)} Core bytes.", flush=True)
        if args.kamotsu is not None:
            production.verify_release(args.kamotsu, raw, info, sources=(source, b""),
                                      open_ids=failures, definitions=definitions)
    if set(inputs) != set(batch.PINS):
        raise ValueError("different program inventory")
    if args.save:
        args.save.mkdir()
        for name, (raw, inventory, source) in inputs.items():
            (args.save/(name+".core.json")).write_bytes(raw)
            (args.save/(name+".inventory.json")).write_bytes(inventory)
            (args.save/(name+".mkt")).write_bytes(source)
    return inputs


def generate(inputs):
    return {"BorrowObserved": render(inputs, False), "BorrowDispatchObserved": render(inputs, True)}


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


def main(batch):
    parser = argparse.ArgumentParser(description=batch.__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--bundle", type=Path, help="read pinned inputs in BUNDLE/s1/nested")
    mode.add_argument("--release", action="store_true", help="compile the observer in release mode")
    parser.set_defaults(dispatch=None)
    if "Dispatch" in batch.PINS:
        parser.add_argument("--dispatch", type=Path, help="read Dispatch and Conflict here with --bundle")
    parser.add_argument("--save", type=Path, help="write all source, Core and inventory triples")
    parser.add_argument("--kamotsu", type=Path, help="also check each native release or refusal")
    parser.add_argument("--report", type=Path, help="new source and conclusion inventory")
    parser.add_argument("--jobs", type=int, default=2, choices=range(1, 9))
    args = parser.parse_args()
    if args.dispatch and not args.bundle:
        parser.error("--dispatch requires --bundle")
    version = (check.LEAN/"lean-toolchain").read_text().strip().split(":v")[-1]
    if not subprocess.check_output(["lean", "--version"], text=True).startswith(f"Lean (version {version},"):
        raise SystemExit(f"expected Lean {version}")
    with TemporaryDirectory(prefix="s1-borrow-chain-") as tmp:
        work = Path(tmp)
        if args.kamotsu:
            digest = sha256(args.kamotsu.read_bytes()).hexdigest()
            print(f"Checking native releases with compiler SHA256 {digest}", flush=True)
        inputs = collect(work, args, batch)
        report = replay(work, inputs, args.jobs, batch)
        if args.kamotsu:
            if digest != sha256(args.kamotsu.read_bytes()).hexdigest():
                raise ValueError("changed compiler during verification")
            report["kamotsu"] = digest
    if args.report:
        with args.report.open("x", encoding="utf-8") as f:
            json.dump(report, f, indent=2, sort_keys=True)
            f.write("\n")


if __name__ == "__main__":
    main(sys.modules[__name__])
