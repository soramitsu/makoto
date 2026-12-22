"""Prove S1 soundness and exact machine observations for open scalar Core."""
import argparse
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import tempfile

import loan_machine as machine
import loan_loops as scan

scalar, check = machine.scalar, machine.check
ROOT = "OpenCore"
PROOFS = [ROOT + name for name in """
Compatibility Count Coverage Direct Generate Inverse Ledger Long Negative Nested Observe
Program Release Safety Table Trace Transition Unbounded
""".split()] + [ROOT]
NATIVE = "Makoto.S1.CoreVC.Native."
NS = NATIVE + ROOT + "."
PIN = "a2480e132d58c2d481a4e8ff6d4684371002e91dfafb9c4197e222ca22d8677c"
TARGETS = """enabled accessible edge_observed advance finish preserve fromComplete privateRun
establish generated correct mainExists observe complete_run exactness safety iffStrong direct
direct_iff stuck badResult diverges nested forget recover splitTrace uniqueTrace connect history
invert restore reverseTrace semantic returns_iff General.complete General.numeric General.reaches
General.covered General.procedures General.sound ledger General.sameTable General.sameGoals
General.sameChecker entry procedure verified fromGoals bytes cannotStick cannotDiverge sound
Count.accepted64 Count.application Count.everyByte Count.entryResult Long.exhausted Long.recovered
Long.verified Long.noOldTable Negative.generated Negative.fault Negative.invalid Negative.rejected
applied""".split()
EXPECTED = {
    key: [f"Replayed {n} receipts in both orders. Rejected 10 edits and two exhausted bounds.",
          f"Ran {m} main steps and {p} procedure steps through the translated operation.",
          "Observed the false assertion fault and 4 longer programs."]
    for key, n, m, p in (("Count", 8, 4785, 4814), ("Guarded", 8, 4795, 4830),
                         ("Nested", 12, 10593, 10644))}


def digest(raw):
    return sha256(raw).hexdigest()


def walk():
    def vector(names):
        return "#[" + ",".join(chr(96) + n for n in names) + "]"

    def own(names):
        return [NS + n for n in names.split()]

    def native(names):
        return [NATIVE + n for n in names.split()]

    def s1(names):
        return ["Makoto.S1." + n for n in names.split()]

    raw = native("Verify.parse Verify.complete_list Verify.series all_valid MixedEntry.sound "
                 "Structured.Replay.sound") + own("ledger General.inspect")
    base = own("translate execute advance preserve generated establish correct safety verified "
               "history nested observe direct_iff") + s1("AllGoals Correct sound wp")
    core = own("reverseTrace invert restore semantic returns_iff") + native(
        "FullTrace.Eval Machine.step") + s1("Run")
    flexible = own("General.regenerate General.ranks General.complete General.reaches "
                   "General.procedures General.covered General.sound")
    flexible += s1("CoreVC.Calls.Mixed.block_sound CoreVC.Calls.Mixed.procedure_sound")
    concrete = [NATIVE + "Example.CheckedMixed." + n for n in
                ("prog", "pkg", "accepted", "all_inputs", "entire", "machine")]
    concrete += own("Count.application Count.accepted64 Long.verified Negative.rejected")
    arithmetic = native("Example.kernel Example.CheckedMixed.replayed")
    cases = [
        ("sound", raw + base + core + flexible + ["Windows.CoreBytes.Projected.unique"],
         concrete + arithmetic),
        ("returns_iff", core + own("observe delta nested"), raw + concrete + s1("sound")),
        ("fromGoals", [n for n in flexible if n != NS + "General.ranks"] + s1("sound wp")
         + own("generated history"), raw + concrete + own("General.ranks")),
        ("Count.everyByte", arithmetic + own("Count.application Count.accepted64 bytes procedure")
         + flexible + raw, concrete[2:6]),
        ("applied", arithmetic + raw + own("Count.application Count.everyByte Count.entryResult"),
         own("Long.verified Negative.rejected")),
        ("Negative.rejected", raw + own("stuck cannotStick Negative.dead Negative.path"),
         own("Count.accepted64 Long.verified")),
    ]
    rows = ",\n    ".join(f"({chr(96)}{NS}{key}, {vector(need)}, {vector(skip)})"
                          for key, need, skip in cases)
    pre, body = scan.walk().split("  for (root,need,skip) in #[", 1)
    tail = body.split("] do\n", 1)[1]
    return pre.replace("import LoanLoopsControls", "import OpenCore") + (
        "  for (root,need,skip) in #[" + rows + "] do\n" + tail)


def projection(bundle):
    mixed = bundle / "mixed"
    raw = (mixed / "report.json").read_bytes()
    check(digest(raw) == scalar.PIN, "different mixed release")
    report = json.loads(raw)
    with tempfile.TemporaryDirectory() as tmp, redirect_stdout(StringIO()):
        _, files, schedule = scalar.create(Path(tmp), mixed)
        rebuilt = scalar.summary(scalar.source_hashes(files), schedule, scalar.inputs(mixed),
                                 report["reports"], report["audits"], report["controls"])
        check(scalar.canonical(rebuilt) == raw, "mixed source or evidence changed")
        sources = {}
        for (scope, name), path in files.items():
            if scope in (scalar.COMMON, "Count"):
                source = path.read_text()
                check(sources.setdefault(name, source) == source, "conflicting module " + name)
    for name in ("Soundness", "Rules", "Control"):
        source = (machine.HERE / (name + ".lean")).read_text()
        check(sources.setdefault(name, source) == source, "conflicting parent " + name)
    new = {name: (machine.HERE / (name + ".lean")).read_text() for name in PROOFS}
    check(not sources.keys() & new.keys(), "conflicting proof")
    closure = machine.closure(sources | new, [ROOT])
    check(new.keys() <= closure.keys(), "missing proof")
    prior = {n: s for n, s in closure.items() if n not in new}
    audit = scalar.verified.theorem_audit(sorted(new), [NS + n for n in TARGETS], [ROOT])
    scan_code = walk()
    vm = (machine.HERE / (ROOT + "VM.lean")).read_text()
    check(set(scalar.imports(vm)) <= closure.keys(), "detached VM import")
    inputs = {}
    for key in scalar.POSITIVE:
        folder = mixed / key
        names = sorted(p.name for p in (folder / "arith.evidence").iterdir())
        names = ["core.json", "arith.ofuda", "Prelude.lean"] + ["arith.evidence/" + n for n in names]
        inputs[key] = {name: digest((folder / name).read_bytes()) for name in names}
    info = dict(parent=scalar.PIN, inputs=inputs, imports=machine.digests(prior),
                proof=machine.digests(new), scripts=machine.digests(dict(audit=audit, walk=scan_code, vm=vm)))
    return prior, new, audit, scan_code, vm, info


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True, help="directory containing mixed/")
    parser.add_argument("--checked", action="append", type=Path, default=[],
                        help="trust prior objects only after matching regenerated source")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive", type=Path)
    mode.add_argument("--work", type=Path)
    args = parser.parse_args()
    check(not args.archive or not args.checked, "offline comparison takes no objects")
    check(not args.work or not args.work.exists(), "use a fresh directory")
    if args.archive:
        raw = (args.archive / "report.json").read_bytes()
        check(digest(raw) == PIN, "wrong OpenCore report")
        archive = json.loads(raw)
    bundle = args.bundle.resolve()
    prior, new, audit, scan_code, vm, info = projection(bundle)
    print(len(prior), "parents and", len(new), "new modules.", flush=True)
    if args.archive:
        check(archive["inputs"] == info and archive["vm"] == EXPECTED and
              set(archive["reports"]) == set(new), "wrong inputs or coverage")
        print("Matched the S1 proof, mixed receipts and controls. No Lean execution.")
        return
    tree = args.work.resolve()
    tree.mkdir()
    if args.checked:
        machine.load_dependencies(tree, [d.resolve() for d in args.checked], prior)
        print("Trusting earlier objects with matching regenerated sources.", flush=True)
    else:
        machine.replay(tree, prior, args.jobs)
    logs = machine.replay(tree, new, args.jobs)
    check(all(all("sorryAx" not in line and "error:" not in line for line in lines)
              for lines in logs.values()), "unexpected replay result")
    assumptions = machine.execute(tree, ["--stdin"], audit)
    check(len(assumptions) == 1 and assumptions[0].startswith("Audited "), "missing audit")
    dependencies = machine.execute(tree, ["--stdin"], scan_code)
    check(len(dependencies) == 6 and all(x.startswith("Verified ") for x in dependencies),
          "missing dependency checks")
    name = ROOT + "VM.lean"
    (tree / name).write_text(vm)
    outputs = {}
    for key in scalar.POSITIVE:
        folder = bundle / "mixed" / key
        names = sorted(p.name for p in (folder / "arith.evidence").iterdir())
        outputs[key] = machine.execute(tree, ["--run", name, str(folder), *names])
        check(outputs[key] == EXPECTED[key], f"wrong controls for {key}: {outputs[key]}")
        print(key, *outputs[key], sep="\n", flush=True)
    check(projection(bundle)[-1] == info, "source or evidence changed during replay")
    raw = scalar.canonical(dict(inputs=info, reports=logs, assumptions=assumptions,
                                dependencies=dependencies, vm=outputs))
    (tree / "report.json").write_bytes(raw)
    print(*assumptions, *dependencies, digest(raw), sep="\n")


if __name__ == "__main__":
    main()
