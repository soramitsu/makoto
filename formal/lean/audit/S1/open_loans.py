"""Replay the OpenLoans general soundness and ownership audit."""
import argparse
import json
from pathlib import Path

import open_core as scalar_parent
import open_loans_example as sample
import open_loans_release as release

machine = scalar_parent.machine
scalar, check, digest = machine.scalar, machine.check, scalar_parent.digest
ROOT = "OpenLoans"
PROOFS = [ROOT + n for n in """
Paths Source Context Round Reach Ready Decode Transfer Verified Evidence Ledger Direct Sample Entry Negative
""".split()] + [ROOT]
ENDPOINTS = [ROOT + "Entry", ROOT + "Negative"]
PIN = "d8dfad76c64dcc2a33874f65f4e2f7bd81da10ca27dffa537d2d07e5fa95585a"
S1 = "Makoto.S1."
MUT = S1 + "Mutable."
PROFILE = MUT + "OpenLoans."
NATIVE = S1 + "CoreVC.Native."
NS = NATIVE + ROOT + "."
EXPECTED = {name: [f"Checked {n} receipts in both file orders. Rejected 10 package edits, "
                   f"3 sequence edits and {n} zeroed witnesses."] for name, n in release.CASES.items()}


def within(ns, names):
    return [ns + x for x in names.split()]


TARGETS = within(PROFILE, """
member aligned_row root_arg argument_roots original_call source Verified.original begin observed seq unwrap branch splitRound again iteration Iteration.advance enterLoop loop
descend follow reached leafRule ready entered prepend descending positions inspected linked exactReturn
returned transfer fromGoals Verified.procedure Verified.restore
""") + within(NS, """
certified replayed refuses ledger validity sound checked unsupported incorrect family direct_check
Sample.inferred Sample.replay Sample.accepted Sample.verified Sample.positions Sample.everyWord
Sample.main_shape Sample.start Sample.first_run Sample.second_run Sample.outer_path Sample.inner_path
Sample.nested Sample.updated Sample.executes Negative.interpretedBad Negative.location
Negative.generatedBad Negative.unsound Negative.aliasRejected Negative.rejected Negative.rejectedAlias
""")


def walk():
    def vector(xs):
        return "#[" + ",".join(chr(96) + x for x in xs) + "]"

    code = within(PROFILE, """linked entered ready reached leafRule follow descend loop iteration
                               exactReturn returned""")
    code += within(MUT, "emit_sound run_sound call_sound correct")
    code += within(S1, "Run Owned.transfer Owned.prepare_iff Owned.exclusive")
    wire = within(NS, "ledger validity replayed certified") + within(
        NATIVE, "Verify.parse Verify.generated all_valid") + ["Windows.CoreBytes.Projected.unique"]
    sample_path = within(NS, "Sample.accepted Sample.verified Sample.nested Sample.everyWord")
    forbidden = sample_path + within(NATIVE, "Example.kernel OpenCore.Count.application")
    nominal = within(NS, "Sample.accepted Sample.identities direct_check") + within(
        NATIVE, "ShortWire.replay Example.kernel")
    scalar = within(NATIVE, "OpenCore.sound")
    cases = [
        (PROFILE + "transfer", code, forbidden + wire[:-1] + scalar),
        (NS + "sound", code + wire + within(PROFILE, "transfer fromGoals source aligned_row original_call argument_roots"), forbidden + scalar),
        (NS + "family", wire + scalar + [NS + "sound"], forbidden),
        (NS + "Sample.executes", [NS + "sound"] + code + wire + nominal + sample_path[1:] +
         within(NS, "Sample.outer_path Sample.inner_path Sample.updated"), scalar),
        (NS + "Negative.rejected", wire + within(NS, "sound incorrect Negative.unsound"),
         forbidden + scalar),
        (NS + "Negative.rejectedAlias", wire + within(NS, "sound unsupported Negative.aliasRejected"),
         forbidden + scalar),
    ]
    rows = ",\n    ".join(f"({chr(96)}{key}, {vector(need)}, {vector(skip)})"
                          for key, need, skip in cases)
    head, body = scalar_parent.walk().split("  for (root,need,skip) in #[", 1)
    tail = body.split("] do\n", 1)[1]
    return head.replace("import OpenCore", "import OpenLoansEntry\nimport OpenLoansNegative") + (
        "  for (root,need,skip) in #[" + rows + "] do\n" + tail)


def dependencies(bundle, parent):
    raw = (parent / "report.json").read_bytes()
    check(digest(raw) == scalar_parent.PIN, "wrong OpenCore report")
    prior, old, _, _, _, info = scalar_parent.projection(bundle)
    check(json.loads(raw)["inputs"] == info, "OpenCore inputs changed")
    prior.update(old)

    def visit(key):
        if key not in prior:
            prior[key] = (machine.HERE / (key + ".lean")).read_text()
            for name in scalar.imports(prior[key]):
                visit(name)

    visit("MutRelease")
    return prior


def projection(bundle, parent, releases):
    prior = dependencies(bundle, parent)
    inventory = release.inventory(releases)
    new = {key: (machine.HERE / (key + ".lean")).read_text() for key in PROOFS}
    prelude = (bundle / "mixed/Count/Prelude.lean").read_bytes()
    generated = sample.modules(releases / "entry", prelude)
    check(not new.keys() & generated.keys(), "overlapping generated modules")
    new.update(generated)
    check(not prior.keys() & new.keys() and machine.closure(prior | new, ENDPOINTS) == prior | new,
          "wrong proof closure")
    audit = scalar.verified.theorem_audit(sorted(new), TARGETS, ENDPOINTS)
    scan = walk()
    vm = (machine.HERE / (ROOT + "VM.lean")).read_text()
    check(set(scalar.imports(vm)) <= new.keys(), "wrong VM imports")
    code = dict(audit=audit, walk=scan, vm=vm)
    for key in ("open_loans_release", "open_loans_example"):
        code[key] = (machine.HERE / (key + ".py")).read_text()
    info = dict(parent=scalar_parent.PIN, releases=inventory, prelude=digest(prelude),
                compiler=release.pinned.COMPILER, observer=release.pinned.OBSERVER,
                imports=machine.digests(prior), proof=machine.digests(new), scripts=machine.digests(code))
    return prior, new, audit, scan, vm, info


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
        check(digest(raw) == PIN, "wrong OpenLoans report")
        archive = json.loads(raw)
    else:
        check(args.releases is not None and not args.work.exists(), "use --releases and a fresh tree")
        releases = args.releases.resolve()
    prior, new, audit, scan, vm, info = projection(bundle, parent, releases)
    print(len(prior), "parents and", len(new), "new modules.", flush=True)
    if args.archive:
        check(archive["inputs"] == info and archive["vm"] == EXPECTED and
              set(archive["reports"]) == set(new), "wrong inputs or coverage")
        print("Matched OpenLoans sources, release bytes, audit and controls. No Lean execution.")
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
    check(projection(bundle, parent, releases)[-1] == info, "source or evidence changed during replay")
    raw = scalar.canonical(dict(inputs=info, **output))
    (tree / "report.json").write_bytes(raw)
    print(digest(raw))
    check(digest(raw) == PIN, "report differs from qualification")


if __name__ == "__main__":
    main()
