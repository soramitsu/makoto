"""Check the S1 package dispatcher, ownership induction and finite observations."""
import argparse
import json
from pathlib import Path

import box_agreement as prior
import combined_example as sample
import combined_release as release

machine, scalar, check, digest = prior.machine, prior.scalar, prior.check, prior.digest
ROOT = "Combined"
PROOFS = [ROOT] + [ROOT + n for n in """
Decode Table Ledger Transfer Boundary Call Protect Trace Sync Verified Prefix General Surface Core Sample Select Negative
""".split()]
ENDPOINTS = [ROOT + "Negative", ROOT + "Core"]
PIN = "48230871b33aa2f9d7e92e5cbaf47e3b7d0fd38d6d704ce7e98f7e4067042f78"
S1, NATIVE, within = prior.S1, prior.NATIVE, prior.within
D = S1 + "Linear.Combined."
N = NATIVE + ROOT + "."
SCALAR = dict(Count=8, Guarded=8, Nested=12, Branch=4, Else=4, First=4, Join=3, Loop=6, Math=4)
SUITES = dict(scalar=SCALAR, loans=prior.boxes.prior.release.CASES, boxes=prior.release.CASES,
              combined=release.CASES)
EXPECTED = {
    f"{suite}/{name}": [
        f"Checked {n} {'scalar' if suite == 'scalar' else 'ownership'} receipts in both file orders. "
        f"Rejected 10 package edits, 3 sequence edits and {n} zeroed witnesses."
    ] for suite, cases in SUITES.items() for name, n in cases.items()
}
TARGETS = within(D, """
unchanged roots moved_iff positions inspected linked source recover transfer inRoute removed restored
boundary checkedEffect protectedBody Trace.together Trace.joint Trace.final globalProtection synchronize
result fromGoals Verified.prefixes interface Interface.domain Interface.reply row Verified.every
""") + within(S1 + "Observation.", "Fills.observations complete progress") + within(N, """
ledger sound checked unsupported incorrect missingTrace family General.dispatched General.sound General.excludes General.declarations
Sample.inferred Sample.replay Sample.accepted Sample.verified Sample.position Sample.everyWord Sample.cleanup
Sample.shape Sample.passBody Sample.invoke Sample.selects Sample.selectedReturn Sample.dispatched
Negative.original Negative.rejected Negative.refuse
""")


def walk():
    def vector(xs):
        return "#[" + ",".join(chr(96) + n for n in xs) + "]"

    source = within(D, "source roots unchanged linked positions inspected")
    loan = within(S1 + "Mutable.OpenLoans.", "entered descending ready returned exactReturn")
    step = within(D, "boundary removed restored inRoute recover") + within(
        S1, "Linear.Agreement.taken Linear.Agreement.moved")
    sync = within(D, "Trace.together Trace.joint Trace.final synchronize") + within(
        S1, "Run Linear.drained Linear.OpenBoxes.nextRound Linear.walk_safe")
    control = within(D, "globalProtection transfer protectedBody checkedEffect fromGoals result")
    proof = source + loan + step + sync + control + within(S1, "Mutable.correct")
    arithmetic = within(NATIVE, "OpenLoans.replayed OpenLoans.certified Verify.generated all_valid")
    ran = within(N, "ledger sound") + arithmetic
    prefix = within(S1, "Observation.complete Observation.Fills.observations Observation.progress")
    sample = within(N, "Sample.accepted Sample.selectedReturn") + within(NATIVE, "Example.kernel")
    earlier = within(NATIVE, "OpenCore.sound OpenLoans.sound OpenBoxes.sound BoxAgreement.sound")
    cases = [
        (D + "boundary", step, earlier + arithmetic + sample),
        (D + "synchronize", sync, earlier + arithmetic + sample),
        (D + "fromGoals", proof, earlier + arithmetic + sample),
        (N + "sound", proof + ran, earlier + sample),
        (S1 + "Observation.progress", prefix, earlier + sample + ran),
        (N + "General.sound", proof + ran + prefix + [D + "Verified.prefixes", NATIVE + "OpenCore.sound"],
         earlier[1:] + sample),
        (N + "General.declarations", proof + ran + prefix +
         within(D, "Verified.every interface Interface.domain Interface.reply row Verified.prefixes") +
         [N + "General.sound", NATIVE + "OpenCore.sound"], earlier[1:] + sample),
        (N + "Sample.selectedReturn", proof + ran + sample +
         within(N, "Sample.invoke Sample.selects") + within(NATIVE, "OpenLoans.direct_check ShortWire.replay"),
         earlier + [N + "Negative.refuse"]),
        (N + "Negative.refuse", [N + "General.sound", N + "Negative.rejected"], sample[:2]),
    ]
    rows = ",\n    ".join(f"({chr(96)}{key}, {vector(need)}, {vector(skip)})"
                          for key, need, skip in cases)
    head, body = prior.boxes.prior.scalar_parent.walk().split("  for (root,need,skip) in #[", 1)
    tail = body.split("] do\n", 1)[1]
    return head.replace("import OpenCore", "import CombinedNegative\nimport CombinedCore") + (
        "  for (root,need,skip) in #[" + rows + "] do\n" + tail)


def folders(args):
    out = {}
    for suite, cases in SUITES.items():
        for name, count in cases.items():
            if suite == "scalar":
                base = "mixed" if name in ("Count", "Nested", "Guarded") else "structured/bundle"
                path = args.bundle / base / name
            elif suite == "combined":
                path = args.releases / name
            else:
                path = getattr(args, suite) / "releases" / name
            check(len(list((path / "arith.evidence").iterdir())) == count, f"wrong receipt count for {name}")
            out[f"{suite}/{name}"] = path
    return out


def projection(args):
    raw = (args.agreement / "report.json").read_bytes()
    check(digest(raw) == prior.PIN, "wrong agreement report")
    previous, added, _, _, _, info = prior.projection(args.bundle, args.parent, args.loans, args.boxes)
    check(json.loads(raw)["inputs"] == info, "wrong agreement inputs")
    old = previous | added
    releases = release.inventory(args.releases)
    prelude = (args.bundle / "mixed/Count/Prelude.lean").read_bytes()
    new = {k: (machine.HERE / (k + ".lean")).read_text() for k in PROOFS}
    generated = sample.modules(args.releases / "pass", prelude)
    check(not new.keys() & generated.keys(), "overlapping generated modules")
    new.update(generated)
    used = machine.closure(old | new, ENDPOINTS)
    check(not old.keys() & new.keys() and new.keys() <= used.keys(), "wrong proof closure")
    before = {k: v for k, v in used.items() if k in old}
    audit = scalar.verified.theorem_audit(sorted(new), TARGETS, ENDPOINTS)
    scan = walk()
    vm = (machine.HERE / (ROOT + "VM.lean")).read_text()
    check(set(scalar.imports(vm)) <= new.keys(), "unexpected VM imports")
    code = dict(audit=audit, walk=scan, vm=vm)
    for key in ("combined_release", "combined_example"):
        code[key] = (machine.HERE / (key + ".py")).read_text()
    inventory = {}
    for key, path in folders(args).items():
        files = [path / "core.json", path / "arith.ofuda", *(path / "arith.evidence").iterdir()]
        inventory[key] = {p.relative_to(path).as_posix(): digest(p.read_bytes()) for p in files}
    info = dict(parent=prior.PIN, releases=releases, inventory=inventory, prelude=digest(prelude),
                imports=machine.digests(before), proof=machine.digests(new), scripts=machine.digests(code))
    return before, new, audit, scan, vm, info


def finish(tree, logs, audit, scan, vm, args):
    check(all(all("sorryAx" not in line and "error:" not in line for line in lines)
              for lines in logs.values()), "unexpected replay result")
    assumptions = machine.execute(tree, ["--stdin"], audit)
    check(len(assumptions) == 1 and assumptions[0].startswith("Audited "), "missing audit")
    dependencies = machine.execute(tree, ["--stdin"], scan)
    check(len(dependencies) == 9 and all(x.startswith("Verified ") for x in dependencies),
          "missing theorem dependencies")
    print(*assumptions, *dependencies, sep="\n", flush=True)
    name = ROOT + "VM.lean"
    (tree / name).write_text(vm)
    outputs = {}
    prelude = args.bundle / "mixed/Count/Prelude.lean"
    for key, folder in folders(args).items():
        names = sorted(p.name for p in (folder / "arith.evidence").iterdir())
        outputs[key] = machine.execute(tree, ["--run", name, str(folder), str(prelude), *names])
        check(outputs[key] == EXPECTED[key], f"wrong controls for {key}: {outputs[key]}")
        print(key, *outputs[key], flush=True)
    return dict(reports=logs, assumptions=assumptions, dependencies=dependencies, vm=outputs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("bundle", "parent", "loans", "boxes", "agreement"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--checked", action="append", type=Path, default=[],
                        help="trust earlier objects only after matching regenerated sources")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    parser.add_argument("--releases", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive", type=Path)
    mode.add_argument("--work", type=Path)
    args = parser.parse_args()
    if args.archive:
        check(not args.checked and args.releases is None, "archive comparison uses its own releases")
        args.releases = args.archive / "releases"
        raw = (args.archive / "report.json").read_bytes()
        check(digest(raw) == PIN, "wrong report digest")
        archive = json.loads(raw)
    else:
        check(args.releases and not args.work.exists(), "supply --releases and a fresh tree")
    for name in ("bundle", "parent", "loans", "boxes", "agreement", "releases"):
        setattr(args, name, getattr(args, name).resolve())
    before, new, audit, scan, vm, info = projection(args)
    print(len(before), "parents and", len(new), "new modules.", flush=True)
    if args.archive:
        check(archive["inputs"] == info and archive["vm"] == EXPECTED and
              set(archive["reports"]) == set(new), "wrong inputs or coverage")
        print("Matched proof sources, inputs and controls for 26 packages. No Lean execution.")
        return
    tree = args.work.resolve()
    tree.mkdir()
    if args.checked:
        machine.load_dependencies(tree, [d.resolve() for d in args.checked], before)
        print("Trusting earlier objects with matching regenerated sources.", flush=True)
    else:
        machine.replay(tree, before, args.jobs)
    logs = machine.replay(tree, new, args.jobs)
    output = finish(tree, logs, audit, scan, vm, args)
    check(projection(args)[-1] == info, "source or evidence changed during replay")
    raw = scalar.canonical(dict(inputs=info, **output))
    (tree / "report.json").write_bytes(raw)
    print(digest(raw))
    check(digest(raw) == PIN, "report differs from qualification")


if __name__ == "__main__":
    main()
