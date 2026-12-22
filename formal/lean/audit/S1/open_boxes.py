"""Replay synchronized ownership and payload proofs for boxed word programs."""
import argparse
import json
from pathlib import Path

import open_boxes_example as sample
import open_boxes_release as release
import open_loans as prior

machine, scalar, check, digest = prior.machine, prior.scalar, prior.check, prior.digest
ROOT = "OpenBoxes"
PROOFS = [ROOT + n for n in ["Shape", "Joint", "Match", "Ledger", "Verified", "Sample", "Select", "Negative", ""]]
LINEAR = "LinearRelease LinearDecode LinearFlow LinearSlots Values Words LinearFrame Instructions".split()
ENDPOINTS = [ROOT + "Select", ROOT + "Negative"]
PIN = "ae6f67501595626fcd6d87fee0661855fb09e43930eb0e6876ed763870939c1f"
S1 = "Makoto.S1."
D = S1 + "Linear.OpenBoxes."
NATIVE = prior.NATIVE
NS = NATIVE + ROOT + "."
EXPECTED = {name: [f"Checked {n} receipts in both file orders. Rejected 10 package edits, "
                   f"3 sequence edits and {n} zeroed witnesses."] for name, n in release.CASES.items()}

within = prior.within
TARGETS = within(D, """
aligned admitted forward outside Joint.payload Joint.owners consumeStep advance resume nextRound couple
pos lookup result fromGoals
""") + within(NS, """
ledger sound checked unsupported rejecting family Sample.inferred Sample.replay Sample.accepted
Sample.verified Sample.position Sample.everyWord Sample.cleanup Sample.shape Sample.passBody Sample.discardBody Sample.onYes Sample.onNo Sample.selects
Sample.selectedReturn Negative.original Negative.unbalanced
Negative.refuse
""")


def walk():
    def vector(xs):
        return "#[" + ",".join(chr(96) + n for n in xs) + "]"

    coupled = within(D, "Joint.owners consumeStep advance resume nextRound") + within(
        S1, "Run Linear.transfer_exec Linear.walk_safe")
    joint = coupled + within(D, "Joint.payload aligned admitted couple result fromGoals") + within(
        S1, "Mutable.OpenLoans.entered Mutable.OpenLoans.descending Mutable.correct "
            "Linear.project_owns Linear.checked Linear.drained")
    evidence = within(NATIVE, "Verify.parse OpenLoans.replayed OpenLoans.certified "
                       "OpenLoans.validity Verify.generated all_valid") + [NS + "ledger"]
    sample_path = within(NS, "Sample.accepted Sample.verified Sample.everyWord")
    forbidden = sample_path + within(NATIVE, "Example.kernel OpenCore.Count.application")
    earlier = within(NATIVE, "OpenCore.sound OpenLoans.sound")
    cases = [
        (D + "couple", coupled, forbidden + earlier + evidence),
        (D + "fromGoals", joint, forbidden + earlier + evidence),
        (NS + "sound", joint + evidence + ["Windows.CoreBytes.Projected.unique"], earlier + forbidden),
        (NS + "family", earlier + [NS + "sound"], forbidden),
        (NS + "Sample.selectedReturn", within(NS, "Sample.onYes Sample.onNo Sample.selects") + joint + evidence + sample_path + [NS + "sound", NS + "Sample.identities"]
         + within(NATIVE, "OpenLoans.direct_check ShortWire.replay Example.kernel"), earlier),
        (NS + "Negative.refuse", evidence + within(NS, "sound unsupported Negative.unbalanced"),
         forbidden + earlier),
    ]
    rows = ",\n    ".join(f"({chr(96)}{key}, {vector(need)}, {vector(skip)})"
                          for key, need, skip in cases)
    head, body = prior.scalar_parent.walk().split("  for (root,need,skip) in #[", 1)
    tail = body.split("] do\n", 1)[1]
    return head.replace("import OpenCore", "import OpenBoxesSelect\nimport OpenBoxesNegative") + (
        "  for (root,need,skip) in #[" + rows + "] do\n" + tail)


def projection(bundle, parent, loans, releases):
    raw = (loans / "report.json").read_bytes()
    check(digest(raw) == prior.PIN, "wrong OpenLoans report")
    original, added, _, _, _, info = prior.projection(bundle, parent, loans / "releases")
    check(json.loads(raw)["inputs"] == info, "wrong OpenLoans inputs")
    old = original | added
    inventory = release.inventory(releases)
    new = {key: (machine.HERE / (key + ".lean")).read_text() for key in PROOFS + LINEAR}
    prelude = (bundle / "mixed/Count/Prelude.lean").read_bytes()
    generated = sample.modules(releases / "split", prelude)
    check(not new.keys() & generated.keys(), "overlapping generated modules")
    new.update(generated)
    used = machine.closure(old | new, ENDPOINTS)
    check(not old.keys() & new.keys() and new.keys() <= used.keys(), "wrong proof closure")
    before = {k: v for k, v in used.items() if k in old}
    audit = scalar.verified.theorem_audit(sorted(set(new) - set(LINEAR)), TARGETS, ENDPOINTS)
    scan = walk()
    vm = (machine.HERE / (ROOT + "VM.lean")).read_text()
    check(set(scalar.imports(vm)) <= new.keys(), "wrong VM imports")
    code = dict(audit=audit, walk=scan, vm=vm)
    for key in ("open_boxes_release", "open_boxes_example"):
        code[key] = (machine.HERE / (key + ".py")).read_text()
    info = dict(parent=prior.PIN, releases=inventory, prelude=digest(prelude),
                imports=machine.digests(before), proof=machine.digests(new), scripts=machine.digests(code))
    return before, new, audit, scan, vm, info


def finish(tree, logs, audit, scan, vm, bundle, releases):
    check(all(all("sorryAx" not in line and "error:" not in line for line in lines)
              for lines in logs.values()), "unexpected replay result")
    assumptions = machine.execute(tree, ["--stdin"], audit)
    check(len(assumptions) == 1 and assumptions[0].startswith("Audited "), "missing audit")
    dependencies = machine.execute(tree, ["--stdin"], scan)
    check(len(dependencies) == 6 and all(x.startswith("Verified ") for x in dependencies),
          "missing theorem dependencies")
    print(*assumptions, *dependencies, sep="\n", flush=True)
    name = ROOT + "VM.lean"
    (tree / name).write_text(vm)
    outputs = {}
    prelude = bundle / "mixed/Count/Prelude.lean"
    for key in release.CASES:
        folder = releases / key
        names = sorted(p.name for p in (folder / "arith.evidence").iterdir())
        args = ["--run", name, str(folder), str(prelude), *names]
        outputs[key] = machine.execute(tree, args)
        check(outputs[key] == EXPECTED[key], f"wrong controls for {key}: {outputs[key]}")
        print(key, *outputs[key], flush=True)
    return dict(reports=logs, assumptions=assumptions, dependencies=dependencies, vm=outputs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True, help="directory containing mixed/")
    parser.add_argument("--parent", type=Path, required=True, help="OpenCore archive")
    parser.add_argument("--loans", type=Path, required=True, help="OpenLoans archive")
    parser.add_argument("--releases", type=Path, help="release directory for fresh replay")
    parser.add_argument("--checked", action="append", type=Path, default=[],
                        help="trust prior objects only after matching regenerated sources")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive", type=Path)
    mode.add_argument("--work", type=Path)
    args = parser.parse_args()
    bundle, parent = args.bundle.resolve(), args.parent.resolve()
    if args.archive:
        check(not args.releases and not args.checked, "archive already includes the release inputs")
        releases = args.archive / "releases"
        raw = (args.archive / "report.json").read_bytes()
        check(digest(raw) == PIN, "wrong OpenBoxes report")
        archive = json.loads(raw)
    else:
        check(args.releases is not None and not args.work.exists(), "use --releases and a fresh tree")
        releases = args.releases.resolve()
    prior, new, audit, scan, vm, info = projection(bundle, parent, args.loans, releases)
    print(len(prior), "parents and", len(new), "modules to rebuild including 8 linear imports.", flush=True)
    if args.archive:
        check(archive["inputs"] == info and archive["vm"] == EXPECTED and
              set(archive["reports"]) == set(new), "wrong inputs or coverage")
        print("Matched OpenBoxes sources, release bytes, audit and controls. No Lean execution.")
        return
    tree = args.work.resolve()
    tree.mkdir()
    if args.checked:
        machine.load_dependencies(tree, [d.resolve() for d in args.checked], prior)
        print("Trusting earlier objects with matching regenerated sources.", flush=True)
    else:
        machine.replay(tree, prior, args.jobs)
    logs = machine.replay(tree, new, args.jobs)
    output = finish(tree, logs, audit, scan, vm, bundle, releases)
    check(projection(bundle, parent, args.loans, releases)[-1] == info, "source or evidence changed during replay")
    raw = scalar.canonical(dict(inputs=info, **output))
    (tree / "report.json").write_bytes(raw)
    print(digest(raw))
    check(digest(raw) == PIN, "report differs from qualification")


if __name__ == "__main__":
    main()
