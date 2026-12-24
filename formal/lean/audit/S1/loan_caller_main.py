"""Check the empty program entry in both complete counter releases."""
import argparse
import json
from pathlib import Path

import loan_caller_borrow as borrower

machine, flow = borrower.machine, borrower.flow
check, digest = borrower.check, borrower.digest
PREFIX = "LoanCallerMain"
MODULES = [PREFIX + n for n in ("Body", "Sequence", "Reader", "")]
NS = borrower.NS + "Main."
PIN = "2942035850887ea3926898e6d28ab046dd8a1cbbe70490c881e91dd2cd215ed2"
TARGETS = """exactFunction identified returns projectedEntry inspect_iff read_iff refines
original bytes run27 run29 releases applications""".split()
EXPECTED = [
    f"Entry 11 at {offset} returned unit with zero events. Rejected 7 edits."
    for offset in (1429, 1577)]


def walk():
    parent = borrower.caller.parent
    native = "Makoto.S1.CoreVC.Native."
    req = [NS + n for n in ("definition", "recognize", "select", "exactFunction", "identified",
                             "NoCalls", "returns", "projectedEntry", "EmptyMain", "original")]
    req += [borrower.NS + n for n in ("inspect", "original", "checked", "Execution", "complete")]
    req += [native + n for n in ("Entry.program", "Entry.scan", "Entry.Complete", "MixedEntry.Stable",
                                "MixedEntry.unique", "MixedEntry.Trace", "MixedEntry.Finishes")]
    req += ["Makoto.S1.Loans.Nested.Borrow.Sequence." + n
            for n in ("Conclusion", "simulate", "entire")]
    req += ["Makoto.S1.sound", "Windows.CoreBytes.Projected.unique"]
    raw = [NS + "read", native + "Verify.parse"]
    known = [NS + n for n in ("run27", "run29", "atNested", "atGrouped")]
    known += [borrower.NS + n for n in ("run27", "run29")]
    exclude = [parent.NS + n for n in ("written27", "written29", "paired")]
    exclude += [borrower.NS + n for n in ("published", "releases")]
    exclude += [borrower.caller.NS + n for n in ("published", "releases")]

    def vector(names):
        return "#[" + ",".join(chr(96) + n for n in names) + "]"

    cases = [("bytes", req + raw, exclude + known),
             ("applications", req + known + [NS + "releases"], exclude)]
    rows = ",\n    ".join(f"({chr(96)}{NS}{key}, {vector(need)}, {vector(skip)})"
                          for key, need, skip in cases)
    pre, body = parent.walk().split("  for (root,need,skip) in #[", 1)
    tail = body.split("] do\n", 1)[1]
    return pre.replace("import " + parent.ROOT, "import " + PREFIX) + (
        "  for (root,need,skip) in #[" + rows + "] do\n" + tail)


def extension(prior):
    new = {n: (machine.HERE / (n + ".lean")).read_text() for n in MODULES}
    check(not prior.keys() & new.keys() and machine.closure(prior | new, [PREFIX]) == prior | new,
          "detached or colliding main module")
    audit = machine.scalar.verified.theorem_audit(
        sorted(new), [NS + name for name in TARGETS], [PREFIX])
    scan = walk()
    vm = (machine.HERE / (PREFIX + "VM.lean")).read_text()
    info = dict(borrower=borrower.PIN, imports=machine.digests(prior), proof=machine.digests(new),
                scripts=machine.digests(dict(audit=audit, walk=scan, vm=vm)))
    return prior, new, audit, scan, vm, info


def projection(bundle, root, loops, release, combined, helper, scalar, previous_report):
    before, previous, _, _, _, inputs = borrower.projection(bundle, root, loops, release, combined, helper, scalar)
    raw = (previous_report / "report.json").read_bytes()
    check(digest(raw) == borrower.PIN and json.loads(raw)["inputs"] == inputs,
          "wrong borrower report or proof sources")
    return extension(before | previous)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("bundle", "dispatch", "loops", "release", "combined", "step", "caller", "borrower"):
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
    if args.archive:
        raw = (args.archive / "report.json").read_bytes()
        check(digest(raw) == PIN, "wrong main report")
        archive = json.loads(raw)
    prior, new, audit, scan, vm, info = projection(
        args.bundle.resolve(), args.dispatch.resolve(), args.loops.resolve(), args.release.resolve(),
        args.combined.resolve(), args.step.resolve(), args.caller.resolve(),
        args.borrower.resolve())
    print(len(prior), "parents and", len(new), "new modules.", flush=True)
    if args.archive:
        check(archive["inputs"] == info and archive["vm"] == EXPECTED and
              set(archive["reports"]) == set(new), "wrong main inputs or coverage")
        print("Matched both unit entries and their empty call traces. No Lean execution.")
        return
    tree = args.work.resolve()
    tree.mkdir()
    if args.checked:
        machine.load_dependencies(tree, [d.resolve() for d in args.checked], prior)
        print("Trusting earlier objects with matching regenerated sources.", flush=True)
    else:
        machine.replay(tree, prior, args.jobs)
    logs = machine.replay(tree, new, args.jobs)
    assumptions = machine.execute(tree, ["--stdin"], audit)
    check(len(assumptions) == 1 and assumptions[0].startswith("Audited "), "missing audit")
    deps = machine.execute(tree, ["--stdin"], scan)
    check(len(deps) == 2 and all(x.startswith("Verified ") for x in deps), "missing scan")
    name = PREFIX + "VM.lean"
    (tree / name).write_text(vm)
    outputs = machine.execute(tree, ["--run", name])
    check(outputs == EXPECTED, "wrong main controls")
    raw = flow.canonical(dict(inputs=info, reports=logs, assumptions=assumptions,
                              dependencies=deps, vm=outputs))
    (tree / "report.json").write_bytes(raw)
    print(*assumptions, *deps, *outputs, digest(raw), sep="\n")


if __name__ == "__main__":
    main()
