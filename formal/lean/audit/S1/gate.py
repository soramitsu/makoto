"""Check gate's two original v2 bounds statements and the random host contract."""
import argparse
import json
import subprocess
from pathlib import Path
from zipfile import ZipFile

import data_cert as cert
import real_goals as real

HERE = Path(__file__).resolve().parent
MODULES = ("GateBounds", "GateControls", "HostBuffers", "GateRandom", "GateReleased", "GateLoop")
TARGETS = ("GateBounds.s6Kernel", "GateBounds.s13Kernel", "GateBounds.site6",
           "GateBounds.site13", "GateBounds.fromReply", "GateBounds.Controls.negativeS6",
           "GateBounds.Controls.negativeS13", "GateRandom.hostFacts", "GateRandom.exactReply",
           "GateRandom.sliceBound", "GateRandom.drawLength", "GateRandom.changes",
           "GateRandom.shortBuffer", "GateRandom.refused", "HostBuffers.exactOutcome",
           "HostBuffers.exactBuffer", "HostBuffers.hostFacts", "HostBuffers.Facts.sliceBound",
           "HostBuffers.shortRead", "HostBuffers.invalidWindows", "HostBuffers.wipeOnly",
           "HostBuffers.noBadWitness", "GateLoop.progress", "GateLoop.draw", "GateLoop.append",
           "GateLoop.waitingIff", "GateLoop.zeros", "GateLoop.zeroThenSuccess",
           "GateLoop.errorThenZero", "GateLoop.malformed")


def sources(roots=MODULES):
    """Read the same host semantics and sequence operations as the other audits."""
    modules = {}
    todo = list(roots)
    while todo:
        name = todo.pop()
        if name in modules:
            continue
        path = HERE / (name + ".lean")
        if name.startswith("Makoto."):
            path = HERE.parents[1] / (name.replace(".", "/") + ".lean")
        modules[name] = path.read_text(encoding="utf-8")
        todo.extend(cert.machine.scalar.imports(modules[name]))
    return modules


def entry_sources():
    """Read the Gate entry closure produced by the same observer as the replay."""
    plan = subprocess.check_output(["sh", HERE / "service.sh", "gate_entry", "--sources"], text=True)
    modules = {}
    for line in plan.splitlines():
        _, name, _, path, digest = line.split()
        raw = (HERE / path).read_bytes()
        real.require(real.sha(raw) == digest and name not in modules, "changed Gate module " + name)
        modules[name] = raw.decode("utf-8")
    real.require("GateEntryResult" in modules, "missing Gate entry")
    return modules


def bind(modules, core, observed, ofuda):
    """Require the ordered Ofuda inventory, then hash the actual types checked by Lean."""
    real.release("gate", observed, ofuda)
    real.require(observed["name"] == "gate" and
                 observed["core"] == cert.identity.tagged("core", core) and
                 observed["prelude"] == cert.identity.tagged("prelude", modules["Makoto.Prelude"].encode()),
                 "wrong gate inputs")
    rows = [g for g in observed["goals"] if g["item"] == "main::draw"]
    ids = [f"main::draw#s{site}.bounds.1" for site in (6, 13)]
    real.require([g["id"] for g in rows] == ids and
                 all(g["class"] == "bounds" and g["kind"] == "function" for g in rows),
                 "wrong draw inventory")
    text = modules["GateReleased"]
    for site, row in zip((6, 13), rows):
        start = f"\ntheorem site{site} :\n"
        real.require(text.count(start) == 1, "missing or repeated statement")
        statement, end, _ = text.split(start)[1].partition(" := by\n")
        domain = dict(prelude=observed["prelude"], definitions=observed["definitions"],
                      rules=observed["rules"], statement=statement)
        goal = cert.identity.tagged("goal", cert.static.rust.canonical(domain))
        real.require(end and goal == row["goal"], f"different statement at site {site}")
    return [row["goal"] for row in rows]


def inputs(folder, archive):
    with ZipFile(archive) as bundle:
        real.require(bundle.namelist().count("gate.ofuda") == 1, "expected one gate Ofuda")
        doc = json.loads(bundle.read("gate.ofuda"), object_pairs_hook=real.unique)
    return (folder / "gate.json").read_bytes(), real.read(folder / "gate.ukehi"), doc


def mutations(modules, files):
    """A change to either exact type or its release context must break the binding."""
    core, rows, doc = files
    text = modules["GateReleased"]
    cases = [
        (modules, core + b"\n", rows, doc),
        (modules, core, {**rows, "rules": 1}, doc),
        (modules, core, {**rows, "goals": rows["goals"][::-1]}, doc),
        (modules, core, rows, {**doc, "assumptions": ["host"]}),
        (modules, core, rows, {**doc, "obligations": doc["obligations"][:-1]}),
    ]
    for name in ("x2_b", "x3_b"):
        claim = f"(0 : Int) < (Makoto.Seq.len {name}) := by"
        real.require(text.count(claim) == 1, "unexpected draw conclusion")
        altered = text.replace(claim, claim.replace("<", "≤"))
        cases.append(({**modules, "GateReleased": altered}, core, rows, doc))
    for case in cases:
        try:
            bind(*case)
        except ValueError:
            continue
        raise ValueError("accepted changed gate inputs")
    return len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, required=True, help="windows-release comparison inputs")
    parser.add_argument("--gate", type=Path, required=True, help="matching reviewed gate.zip")
    parser.add_argument("--work", type=Path, required=True, help="new proof directory")
    args = parser.parse_args()
    check(args)


def check(args):
    modules = sources()
    files = inputs(args.inputs, args.gate)
    goals = bind(modules, *files)
    refused = mutations(modules, files)
    tree = args.work.resolve()
    tree.mkdir(parents=True)
    cert.machine.replay(tree, modules, 2)
    audit = cert.machine.scalar.verified.theorem_audit(
        MODULES, ["Makoto.S1." + name for name in TARGETS], ["GateReleased", "GateControls", "GateLoop"])
    result = cert.machine.execute(tree, ["--stdin"], audit)
    real.require(modules == sources() and files == inputs(args.inputs, args.gate), "inputs changed")
    print(*result, sep="\n")
    print(f"Refused {refused} changes to the binding.")
    print("gate main::draw", *goals)
    return ["main::draw#s6.bounds.1", "main::draw#s13.bounds.1"]


if __name__ == "__main__":
    main()
