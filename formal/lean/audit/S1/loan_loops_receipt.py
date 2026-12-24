"""Check recognized loop heads against their actual ordered receipt positions."""
import argparse
import json
from pathlib import Path

import loan_loops as loops
import loan_recognize_release as issuance

machine, flow = loops.machine, loops.flow
check, digest = loops.check, loops.digest
PREFIX = "LoanLoopsReceipt"
HAND = ("Sites", "Index", "Paths", "", "Syntax", "Resolved", "Rules", "Return", "Earlier",
        "Latest", "Mismatch", "Paired")
ROOT = PREFIX + "Paired"
NS = loops.NS + "Receipt."
PIN = "4e9245e45cb0c23cc52f18c99dbfbe987ab4f5ce907f982f3bd2881b9a58af26"
TARGETS = """inspect_iff read_iff ordered listed total named extra associated head ended history
checked bytes refines changed_label repeated_input changed_classes member record resolved realize
takeProof live27 live29 viaTable replay27 replay29 backToCaller exit27 exit29
count27 olderPlan olderAlignment oldCheck texts27 direct27 index27 written27 released27
count29 latestPlan latestAlignment newCheck texts29 direct29 index29 written29 released29
mismatch annotation_only moved paired""".split()
EXPECTED = [
    f"Matched {n} positions and statements. Rejected 7 rehashed class changes, "
    "one moved site and 4 edited IDs." for n in (27, 29)]


def expressions(folder, count):
    goals = json.loads((folder / "inventory.json").read_bytes())["goals"]
    if len(goals) != count:
        raise ValueError("wrong inventory length")

    def block(name, subset):
        parts = []
        for row in subset:
            identifier = json.dumps(row["id"], ensure_ascii=False)
            expression = row["statement"]
            parts.append(f"publishedClaim% {identifier} {{{expression}}}")
        return f"def {name}{count} : List Claim := [\n  " + ",\n  ".join(parts) + "]\n"

    return """import LoanLoopsReceiptSyntax

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

""" + block("borrower", goals[:16]) + "\n" + block("scalar", goals[16:]) + f"""
theorem count{count} : (borrower{count} ++ scalar{count}).length = {count} := rfl

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
"""


def walk():
    required = [NS + name for name in (
        "inspect", "compile", "classes", "scalar", "checkpoint", "Aligned", "ordered",
        "listed", "associated", "ended", "history", "checked", "Execution")]
    required += [loops.NS + name for name in (
        "sound", "source", "measured", "preserve", "iteration", "all_ranks")]
    release = issuance.NS + "."
    required += [release + name for name in (
        "authenticate", "ledger", "position", "anchored", "distinct")]
    required += ["Makoto.S1.Control.simulation", "Windows.CoreBytes.Projected.unique"]
    raw = [NS + "read", "Makoto.S1.CoreVC.Native.Verify.parse"]
    observed = [NS + name for name in (
        "released27", "released29", "record", "member", "realize", "resolved", "named",
        "texts27", "texts29", "borrower27", "borrower29", "scalar27", "scalar29",
        "oldCheck", "newCheck")]
    observed += [release + name for name in (
        "earlierComplete", "latestComplete", "arithmetic", "statements")]
    observed += [issuance.ACTIVE + "." + kind + str(i) for i in range(17, 30)
                 for kind in ("run", "valid")]
    negatives = [NS + name for name in ("moved", "mismatch", "annotation_only", "changed_classes")]
    excluded = [loops.family.NS + ".witness", loops.NS + "unmarked"]

    def vector(names):
        return "#[" + ",".join(chr(96) + n for n in names) + "]"

    ns = loops.family.NS + "."
    evidence = [NS + name for name in ("takeProof", "viaTable", "backToCaller", "resolved")]
    evidence += [ns + name for name in ("Frames.family", "Frames.strengthen", "checked")]
    evidence += ["Makoto.S1.Control.simulation"]
    alternate = [ns + name for name in (
        "Infer.generate", "Infer.all_schedules", "Release.live", "Release.runs")]
    alternate += [NS + name for name in ("history", "ended", "checked", "written27", "written29")]
    alternate += [loops.NS + "sound", loops.base.NS + "sound"]
    observed += [NS + name for name in ("exit27", "exit29", "takeProof", "viaTable", "backToCaller")]
    cases = [("bytes", required + raw, excluded + observed + negatives),
             ("exit27", evidence + [NS + "live27", NS + "replay27", ns + "previous"],
              alternate + [NS + "live29", ns + "Release.rules"]),
             ("exit29", evidence + [NS + "live29", NS + "replay29", ns + "Release.rules"],
              alternate + [NS + "live27", ns + "previous"]),
             ("paired", required + observed, negatives)]
    rows = ",\n    ".join(f"({chr(96)}{NS}{key}, {vector(need)}, {vector(skip)})"
                          for key, need, skip in cases)
    prefix, suffix = loops.walk().split("  for (root,need,skip) in #[", 1)
    tail = suffix.split("] do\n", 1)[1]
    return prefix.replace("import LoanLoopsControls", "import " + ROOT) + (
        "  for (root,need,skip) in #[" + rows + "] do\n" + tail)


def extension(prior, root):
    new = {PREFIX + n: (machine.HERE / (PREFIX + n + ".lean")).read_text() for n in HAND}
    for folder, n in (("nested", 27), ("canonical/release", 29)):
        new[PREFIX + "Claims" + str(n)] = expressions(root / folder, n)
    check(not prior.keys() & new.keys() and machine.closure(prior | new, [ROOT]) == prior | new,
          "detached or colliding proof module")
    audit = machine.scalar.verified.theorem_audit(
        sorted(new), [NS + name for name in TARGETS], [ROOT])
    return new, audit, walk(), (machine.HERE / (PREFIX + "VM.lean")).read_text()


def projection(bundle, root, annotations, release):
    before, prior_loops, audit, scan, vm, data = loops.projection(bundle, root)
    raw = (annotations / "report.json").read_bytes()
    expected = dict(recognize=loops.base.PIN, imports=machine.digests(before),
                    proof=machine.digests(prior_loops),
                    scripts=machine.digests(dict(audit=audit, walk=scan, vm=vm)),
                    core={k: digest(v) for k, v in data.items()})
    check(digest(raw) == loops.PIN and json.loads(raw)["inputs"] == expected,
          "wrong annotation report or proof sources")
    common, signed, _, _, _, inputs = issuance.projection(bundle, root, release)
    raw = (release / "report.json").read_bytes()
    check(digest(raw) == issuance.PIN and json.loads(raw)["inputs"] == inputs,
          "wrong receipt report or proof sources")
    check(before == common and not prior_loops.keys() & signed.keys(), "wrong shared closure")
    prior = before | prior_loops | signed
    new, audit, deps, vm = extension(prior, root)
    info = dict(loops=loops.PIN, release=issuance.PIN, imports=machine.digests(prior),
                proof=machine.digests(new), scripts=machine.digests(dict(audit=audit, walk=deps, vm=vm)))
    return prior, new, audit, deps, vm, info


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("bundle", "dispatch", "loops", "release"):
        p.add_argument("--" + key, type=Path, required=True)
    p.add_argument("--checked", action="append", type=Path, default=[],
                   help="trust supplied objects after matching regenerated parent sources")
    p.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive", type=Path)
    mode.add_argument("--work", type=Path)
    args = p.parse_args()
    check(not args.archive or not args.checked, "offline comparison takes no objects")
    check(not args.work or not args.work.exists(), "use a fresh directory")
    prior, new, audit, scan, vm, info = projection(
        args.bundle.resolve(), args.dispatch.resolve(), args.loops.resolve(), args.release.resolve())
    print(len(prior), "parents and", len(new), "new modules.", flush=True)
    if args.archive:
        raw = (args.archive / "report.json").read_bytes()
        check(digest(raw) == PIN and json.loads(raw)["inputs"] == info and
              json.loads(raw)["vm"] == EXPECTED, "wrong combined report")
        print("Matched both loops, receipt tables and all 56 statements. No Lean execution.")
        return
    tree = args.work.resolve()
    tree.mkdir()
    if args.checked:
        machine.load_dependencies(tree, [d.resolve() for d in args.checked], prior)
        print("Trusting earlier objects with matching regenerated sources.", flush=True)
    else:
        machine.replay(tree, prior, args.jobs)
    logs = machine.replay(tree, new, 1)
    assumptions = machine.execute(tree, ["--stdin"], audit)
    check(len(assumptions) == 1 and assumptions[0].startswith("Audited "), "missing audit")
    deps = machine.execute(tree, ["--stdin"], scan)
    check(len(deps) == 4 and all(x.startswith("Verified ") for x in deps), "missing scan")
    name = PREFIX + "VM.lean"
    (tree / name).write_text(vm)
    outputs = machine.execute(tree, ["--run", name])
    check(outputs == EXPECTED, "wrong receipt controls")
    raw = flow.canonical(dict(inputs=info, reports=logs, assumptions=assumptions,
                              dependencies=deps, vm=outputs))
    (tree / "report.json").write_bytes(raw)
    print(*assumptions, *deps, *outputs, digest(raw), sep="\n")


if __name__ == "__main__":
    main()
