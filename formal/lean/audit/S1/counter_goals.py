"""Regenerate the mixed counter inventory in Lean and prove the original propositions."""
import argparse
import json
from collections import Counter
from pathlib import Path

import counter as prior
import counter_matrices as matrices

machine, scalar, cases = prior.machine, prior.scalar, prior.cases
check, digest, within = prior.check, prior.digest, prior.within
MODULES = ["CounterGoalSyntax", "CounterGoalScope", "CounterGoalOps", "CounterGoalLoops",
           "CounterGoals", "CounterGoalPacket"]
ROOT = ["CounterGoalPacket"]
G = prior.C + "Goals."
TARGETS = within(G, "bound current boundAt order derived fromBytes aligned sound")
PIN = "70bccd7b7f7525cf04bc9096768fe2d63e3e5e165bb7a4269e0044fff72e85b3"
EMIT = "CounterGoalEmit.lean"
VM = "CounterGoalReplay.lean"
ORIGINAL = "CounterOriginal"
EXPECTED = [
    "combined 24 receipts, 18 Core edits, 6 renamed goals, 8 package edits",
    "nested 27 receipts, 20 Core edits, 9 renamed goals, 8 package edits",
    "release 29 receipts, 21 Core edits, 11 renamed goals, 8 package edits",
]
GENERATED = ["generated combined 24", "generated nested 27", "generated release 29"]


def walk():
    def vector(names):
        return "#[" + ",".join(chr(96) + name for name in names) + "]"

    core = within(G, "read generate enter step selector invoke countGoals inner joinExit") + [
        prior.C + "Read.check"]
    evidence = within(prior.C, "Evidence.one Evidence.every Evidence.replayed Packet.sound") + [
        prior.aggregate.B + "Sequence.Certificates.kernel", "NativeProof.DirectAffineGoal.accepted_refutes"]
    rows = [
        (G + "fromBytes", core + [prior.C + "checked"], evidence),
        (G + "check", core + within(prior.C, "Evidence.one Packet.check"), []),
        (G + "sound", core + evidence + within(G, "aligned fromBytes") + [prior.C + "execution"], []),
    ]
    specs = ",\n    ".join(f"({chr(96)}{key}, {vector(need)}, {vector(skip)})"
                            for key, need, skip in rows)
    head, body = prior.walk().split("  for (root,need,skip) in #[", 1)
    return head.replace("import CounterPacket", "import CounterGoalPacket") + (
        "  for (root,need,skip) in #[" + specs + "] do\n" + body.split("] do\n", 1)[1])


def projection(args):
    parents, original, _, _, _, captures, info = prior.projection(args)
    raw = (args.counters / "report.json").read_bytes()
    check(digest(raw) == prior.PIN and json.loads(raw)["inputs"] == info, "wrong counter proof")
    pool = parents | original
    new = {key: (machine.HERE / (key + ".lean")).read_text() for key in MODULES}
    used = machine.closure(pool | new, ROOT + ["Makoto.V2", "Makoto.Proof.Termination"])
    check(not pool.keys() & new.keys() and new.keys() <= used.keys(), "wrong goal proof closure")
    before = {k: v for k, v in used.items() if k in pool}
    audit = scalar.verified.theorem_audit(sorted(new), TARGETS, ROOT)
    scripts = {f: (machine.HERE / f).read_text() for f in [
        EMIT, VM, "counter_matrices.py", "counter_matrix_syntax.py"]}
    scripts.update(audit=audit, scan=walk())
    inputs = dict(counters=prior.PIN, imports=machine.digests(before), proof=machine.digests(new),
                  scripts=machine.digests(scripts))
    return before, new, scripts, captures, inputs


def originals(definitions, outputs):
    src = "import Makoto.V2\n" + definitions + "\nset_option maxHeartbeats 3000000\n\n"
    names = []
    for package, goals in outputs.items():
        for i, goal in enumerate(goals):
            name = f"{package}Claim{i}"
            names.append(name)
            src += f"""theorem {name} : {goal["statement"]} := by
  intros
  first
  | omega
  | subst_vars
    omega
  | subst_vars
    simp at *
    omega
  | subst_vars
    simp [Makoto.Seq.len,Makoto.V2.list_slice] at *
    omega

"""
    check(len(names) == 80 and len(set(names)) == 80, "incomplete original proposition list")
    claim = outputs["combined"][0]["statement"]
    left, right = claim.rsplit(" < ", 1)
    names.append("oppositeBound")
    src += f"""theorem oppositeBound : ¬ ({left} > {right}) := by
  intro supposed
  specialize supposed [0] 0 0 [0]
  simp [Makoto.Seq.len, Makoto.Seq.get] at supposed
  obtain ⟨w,lo,hi,bad⟩ := supposed (by
    intro i low high
    have : i = 0 := by omega
    subst i
    decide)
  have : w = 0 := by omega
  subst w
  simp at bad

"""
    return src, scalar.verified.theorem_audit([ORIGINAL], names, [ORIGINAL])


def controls(core, numeric, files):
    edits = {k: data for k, data in files.items() if k.startswith("mutations/")}
    tree = json.loads(core)
    tree["fns"][9]["locals"][0]["origin"]["Source"]["name"] = "seed"
    edits["renamed.json"] = cases.canonical(tree)
    edits["matrices.json"] = cases.canonical(numeric)
    return edits


def compare(args, directory, captures):
    outputs, inputs, checks, blocks = {}, {}, {}, set()
    for key in cases.PACKAGES:
        pkg = args.dispatch / key
        dst = directory / pkg.name
        raw = (dst / "inventory.json").read_bytes()
        generated = json.loads(raw)
        check(raw == cases.canonical(generated), "noncanonical generated JSON")
        definitions = (dst / "definitions.txt").read_bytes()
        blocks.add(definitions)
        check(definitions == (pkg / "definitions.txt").read_bytes(), "definition mismatch")
        files = captures[pkg.name]
        rows = json.loads(files["rows.json"])
        goals = generated["goals"]
        outputs[pkg.name] = goals
        computed = [matrices.derive(g["statement"], g["class"], g["selector"]) for g in goals]
        check(cases.canonical(computed) == cases.canonical([r[3:] for r in rows]),
              "signed matrix mismatch")
        expected = json.loads((pkg / "inventory.json").read_bytes())
        manifest = json.loads((pkg / "arith.ofuda").read_bytes())
        receipts = {}
        for g, row, ob in zip(expected["goals"], rows, manifest["obligations"], strict=True):
            file = ob["evidence"].removeprefix("sha256:")
            evidence = (pkg / "arith.evidence" / file).read_bytes()
            receipts[file] = digest(evidence)
            cert = json.loads(evidence)
            check(row[:2] == [g["id"], g["class"]] and cert["id"] == ob["id"] == g["id"] and
                  ob["goal"] == g["digest"] == cert["goal"] and cert["translation"] == row[2],
                  "ordered ledger mismatch")
            g.update(selector=row[2], prepared=cert.get("prepared", False))
        check(cases.canonical(expected) == raw, f"generated rule-2 inventory mismatch in {key}")
        check(len(receipts) == len(goals) and
              set(receipts) == {f.name for f in (pkg / "arith.evidence").iterdir()},
              "different evidence files")
        edits = controls((pkg / "core.json").read_bytes(), computed, files)
        checks[pkg.name] = edits
        inputs[pkg.name] = dict(inventory=digest(raw), definitions=digest(definitions),
            evidence=receipts, goals=len(goals), statements=sum(len(g["statement"].encode()) for g in goals),
            classes=Counter(g["class"] for g in goals), selectors=Counter(g["selector"] for g in goals),
            prepared=sum(g["prepared"] for g in goals), branches=sum(len(bs) for _, bs in computed),
            edits={k: digest(v) for k, v in edits.items()})
    check(len(blocks) == 1, "expected one shared definition block")
    src, audit = originals(blocks.pop().decode(), outputs)
    return checks, src, audit, dict(data=inputs, original=digest(src.encode()), audit=digest(audit.encode()))



def validate(data, inputs, generated):
    check(data["inputs"] == inputs and data["generated"] == generated, "input or generation drift")
    check(set(data["replay"]) == set(MODULES + [ORIGINAL]), "missing theorem module")
    check(data["goals"] == GENERATED and data["controls"] == EXPECTED, "unexpected coverage")
    check(len(data["assumptions"]) == 2 and all(s.startswith("Audited ") for s in data["assumptions"]),
          "missing assumption audit")
    check(len(data["dependencies"]) == 3 and all(s.startswith("Verified ") for s in data["dependencies"]),
          "wrong dependency checks")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    roots = ("bundle", "parent", "loans", "boxes", "agreement", "integrated", "dispatch",
             "recognized", "aggregates", "counters")
    for name in roots:
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--checked", action="append", type=Path, default=[],
                        help="trust earlier objects after comparing regenerated parent sources")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive", type=Path)
    mode.add_argument("--work", type=Path)
    args = parser.parse_args()
    for name in roots:
        setattr(args, name, getattr(args, name).resolve())
    args.releases = args.integrated / "releases"
    before, new, scripts, captures, inputs = projection(args)
    print(len(before), "parents and", len(new) + 1, "new modules.", flush=True)
    if args.archive:
        check(not args.checked, "archive comparison does not use Lean inputs")
        raw = (args.archive / "report.json").read_bytes()
        check(digest(raw) == PIN, "wrong goal report")
        _, src, _, generated = compare(args, args.archive / "generated", captures)
        check((args.archive / (ORIGINAL + ".lean")).read_bytes() == src.encode(), "proof source mismatch")
        validate(json.loads(raw), inputs, generated)
        print("Matched 80 ordered rule-2 statements, signed matrices and original proofs. No Lean execution.")
        return
    tree = args.work.resolve()
    tree.mkdir()
    if args.checked:
        machine.load_dependencies(tree, [d.resolve() for d in args.checked], before)
        print("Trusting earlier objects with matching regenerated sources.", flush=True)
    else:
        machine.replay(tree, before, args.jobs)
    logs = machine.replay(tree, new, args.jobs)
    assumptions = machine.execute(tree, ["--stdin"], scripts["audit"])
    dependencies = machine.execute(tree, ["--stdin"], scripts["scan"])
    print(*assumptions, *dependencies, sep="\n", flush=True)
    prelude = args.bundle / "mixed/Count/Prelude.lean"
    paths = [str(args.dispatch / root) for root in cases.PACKAGES]
    for file in (EMIT, VM):
        (tree / file).write_text(scripts[file])
    goals = machine.execute(tree, ["--run", EMIT, str(prelude), str(tree / "generated"), *paths])
    print(*goals, sep="\n", flush=True)
    checks, src, audit, generated = compare(args, tree / "generated", captures)
    logs.update(machine.replay(tree, {ORIGINAL: src}, args.jobs))
    assumptions.extend(machine.execute(tree, ["--stdin"], audit))
    print(assumptions[-1], flush=True)
    cases.write(tree / "controls", checks)
    edits = machine.execute(tree, ["--run", VM, str(prelude), str(tree / "controls"), *paths])
    print(*edits, sep="\n", flush=True)
    check(projection(args)[-1] == inputs, "input changed during replay")
    check(compare(args, tree / "generated", captures)[-1] == generated, "changed generated controls")
    data = dict(inputs=inputs, generated=generated, replay=logs, assumptions=assumptions,
                dependencies=dependencies, goals=goals, controls=edits)
    validate(data, inputs, generated)
    raw = scalar.canonical(data)
    (tree / "report.json").write_bytes(raw)
    print(digest(raw))
    check(digest(raw) == PIN, "different goal report")


if __name__ == "__main__":
    main()
