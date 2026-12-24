"""Recheck owner and word agreement throughout each linear execution."""
import argparse
import json
from pathlib import Path

import open_boxes as boxes
import open_boxes_release as release

machine, scalar, check, digest = boxes.machine, boxes.scalar, boxes.check, boxes.digest
ROOT = "BoxAgreement"
PROOFS = [ROOT + n for n in ["Slots", "Effects", "Check", "Trace", "Match", "Verified", "", "Sample"]]
ENDPOINTS = [ROOT + "Sample"]
PIN = "8679fa0ddedc741636c543be63d2dd2d084de3d8f0d5a48f332d172ae594966d"
S1 = "Makoto.S1."
D = S1 + "Linear.Agreement."
NATIVE = boxes.NATIVE
NS = NATIVE + ROOT + "."
EXPECTED = boxes.EXPECTED
within = boxes.within
TARGETS = within(D, """
initial_ok Agree.clearAt Agree.write Agree.update moved taken inert relocated resumed returned copiedWord
checkedEffect protectedBody Together.joint Together.final synchronize lifting extension
""") + within(NS, "inspect sound checked covering acceptedSplit path controls")


def walk():
    def vector(xs):
        return "#[" + ",".join(chr(96) + n for n in xs) + "]"

    writes = within(D, "resumed returned moved taken inert relocated copiedWord checkedEffect protectedBody")
    matching = within(D, "Together.joint Together.final synchronize") + within(
        S1, "Run Linear.OpenBoxes.consumeStep Linear.OpenBoxes.nextRound Linear.walk_safe")
    evidence = within(NATIVE, "OpenBoxes.sound OpenLoans.replayed OpenLoans.certified Verify.generated all_valid")
    concrete = within(NS, "path acceptedSplit") + within(
        NATIVE, "OpenBoxes.Sample.accepted OpenBoxes.Sample.everyWord Example.kernel")
    base = matching + writes + within(D, "lifting extension initial_ok")
    cases = [
        (D + "protectedBody", writes, concrete + evidence),
        (D + "synchronize", matching, concrete + evidence),
        (D + "extension", base, concrete + evidence),
        (NS + "sound", base + evidence + [NS + "inspect"], concrete),
        (NS + "path", base + evidence + concrete[1:] + within(NATIVE, "OpenBoxes.Sample.selects")
         + [NS + "sound"], [NS + "controls"]),
        (NS + "controls", within(D, "effect checkCall"), concrete + evidence),
    ]
    rows = ",\n    ".join(f"({chr(96)}{key}, {vector(need)}, {vector(skip)})"
                          for key, need, skip in cases)
    head, body = boxes.prior.scalar_parent.walk().split("  for (root,need,skip) in #[", 1)
    tail = body.split("] do\n", 1)[1]
    return head.replace("import OpenCore", "import BoxAgreementSample") + (
        "  for (root,need,skip) in #[" + rows + "] do\n" + tail)


def projection(bundle, parent, loans, archive):
    raw = (archive / "report.json").read_bytes()
    check(digest(raw) == boxes.PIN, "wrong OpenBoxes report")
    original, added, _, _, _, info = boxes.projection(bundle, parent, loans, archive / "releases")
    check(json.loads(raw)["inputs"] == info, "wrong OpenBoxes inputs")
    old = original | added
    new = {key: (machine.HERE / (key + ".lean")).read_text() for key in PROOFS}
    used = machine.closure(old | new, ENDPOINTS)
    check(not old.keys() & new.keys() and new.keys() <= used.keys(), "wrong proof closure")
    before = {k: v for k, v in used.items() if k in old}
    audit = scalar.verified.theorem_audit(sorted(new), TARGETS, ENDPOINTS)
    scan = walk()
    vm = (machine.HERE / (ROOT + "VM.lean")).read_text()
    check(set(scalar.imports(vm)) <= new.keys(), "wrong VM imports")
    info = dict(parent=boxes.PIN, imports=machine.digests(before), proof=machine.digests(new),
                scripts=machine.digests(dict(audit=audit, walk=scan, vm=vm)))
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
    parser.add_argument("--boxes", type=Path, required=True, help="OpenBoxes archive")
    parser.add_argument("--checked", action="append", type=Path, default=[],
                        help="trust prior objects only after matching regenerated sources")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive", type=Path)
    mode.add_argument("--work", type=Path)
    args = parser.parse_args()
    bundle, parent = args.bundle.resolve(), args.parent.resolve()
    if args.archive:
        check(not args.checked, "offline comparison takes no objects")

        raw = (args.archive / "report.json").read_bytes()
        check(digest(raw) == PIN, "wrong BoxAgreement report")
        archive = json.loads(raw)
    else:
        check(not args.work.exists(), "use a fresh tree")
    releases = args.boxes.resolve() / "releases"
    prior, new, audit, scan, vm, info = projection(bundle, parent, args.loans, args.boxes)
    print(len(prior), "parents and", len(new), "new modules.", flush=True)
    if args.archive:
        check(archive["inputs"] == info and archive["vm"] == EXPECTED and
              set(archive["reports"]) == set(new), "wrong inputs or coverage")
        print("Matched BoxAgreement sources, release bytes, audit and controls. No Lean execution.")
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
    check(projection(bundle, parent, args.loans, args.boxes)[-1] == info, "source or evidence changed during replay")
    raw = scalar.canonical(dict(inputs=info, **output))
    (tree / "report.json").write_bytes(raw)
    print(digest(raw))
    check(digest(raw) == PIN, "report differs from qualification")


if __name__ == "__main__":
    main()
