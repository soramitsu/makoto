"""Reconstruct, replay and prove the entire private counter inventory."""
import argparse
import json
from pathlib import Path

import loan_caller as caller

machine, flow = caller.machine, caller.flow
check, digest = caller.check, caller.digest
PREFIX = "LoanCallerBorrow"
MODULES = [PREFIX + n for n in ("Syntax", "Source", "Compare", "Reader", "Ledger", "Earlier", "Instances",
                                "Sound", "")]
NS = caller.NS + "Borrower."
PIN = "74ace33c782c8c01be70be1133699b5742d8238433b19757c4a0b0979c793e3b"
TARGETS = """exactCount originalType source exactEarlier exactLater alignment ordered checks_iff
inspect_iff read_iff refines together statements complete earlierReceipt earlierLedger helperFile earlierHelper earlierScalar run27 run29 checked original bytes full
changed projected releases published""".split()
EXPECTED = [
    f"Verified all {n} rows. Rejected 16 text, 18 file and 4 Core edits."
    for n in (27, 29)]


def walk():
    parent = caller.parent
    borrower = "Makoto.S1.Loans.Nested.Borrow."
    seq = borrower + "Sequence."
    cert = seq + "Certificates."
    link = cert + "Link.Combined."
    req = [NS + n for n in ("procedures", "Exact", "generated", "claims", "originalType",
                             "first16", "Checks", "checks_iff", "ordered", "inspect",
                             "inspect_iff", "complete", "statements", "checked", "original")]
    req += [caller.NS + n for n in ("original", "cover", "statementTruth", "arithmetic",
                                    "position", "applies")]
    req += [caller.step.NS + n for n in ("arithmetic", "position", "checked")]
    req += [parent.NS + n for n in ("record", "ordered", "viaTable", "named")]
    req += [cert + n for n in ("Issued", "checked", "replay", "kernel", "fanDisjoint",
                               "dispatchDisjoint", "dispatchBound", "firstSlice", "secondSlice")]
    req += [borrower + "Lengths.Use." + n for n in ("covers", "viaObligations")]
    req += [seq + "entire", "Makoto.S1.sound", "Makoto.S1.Correct",
            "NativeProof.FieldSlice.Receipt.replay",
            "Makoto.S1.Control.simulation", "Windows.CoreBytes.Projected.unique"]
    raw = [NS + "read", "Makoto.S1.CoreVC.Native.Verify.parse"]
    known = [NS + n for n in ("run27", "run29", "exactEarlier", "exactLater")]
    known += [caller.NS + "run29", NS + "earlierReceipt", NS + "earlierScalar", NS + "helperFile"]
    known += [link + name + ".issued" for name in ("Second", "Third")]
    compare = [NS + "alignment", caller.NS + "alignment"]
    compare += [parent.NS + n for n in ("borrower27", "borrower29", "scalar27", "scalar29")]
    exclude = [parent.NS + n for n in ("written27", "written29", "live27", "live29",
                                        "paired", "takeProof")]
    exclude += [caller.NS + n for n in ("published", "releases", "run27")]
    exclude += [link + "Second.bound", parent.NS + "oldCheck", caller.step.NS + "run27"]
    exclude += [link + name + "." + key for name in ("Second", "Third")
                for key in ("closed", "original")]
    exclude += [parent.loops.family.NS + ".Infer.generate", parent.loops.family.NS + ".Release.live",
                parent.issuance.NS + ".statements"]

    def vector(names):
        return "#[" + ",".join(chr(96) + n for n in names) + "]"

    cases = [("bytes", req + raw, exclude + known + compare),
             ("releases", req + known, exclude + compare),
             ("published", req + known + compare + [NS + "releases", NS + "projected"], exclude)]
    rows = ",\n    ".join(f"({chr(96)}{NS}{key}, {vector(need)}, {vector(skip)})"
                          for key, need, skip in cases)
    pre, body = parent.walk().split("  for (root,need,skip) in #[", 1)
    tail = body.split("] do\n", 1)[1]
    return pre.replace("import " + parent.ROOT, "import " + PREFIX) + (
        "  for (root,need,skip) in #[" + rows + "] do\n" + tail)


def extension(prior):
    new = {n: (machine.HERE / (n + ".lean")).read_text() for n in MODULES}
    check(not prior.keys() & new.keys() and machine.closure(prior | new, [PREFIX]) == prior | new,
          "detached or colliding borrower module")
    audit = machine.scalar.verified.theorem_audit(
        sorted(new), [NS + name for name in TARGETS], [PREFIX])
    scan = walk()
    vm = (machine.HERE / (PREFIX + "VM.lean")).read_text()
    info = dict(caller=caller.PIN, imports=machine.digests(prior), proof=machine.digests(new),
                scripts=machine.digests(dict(audit=audit, walk=scan, vm=vm)))
    return prior, new, audit, scan, vm, info


def projection(bundle, root, loops, release, combined, helper, scalar):
    before, previous, _, _, _, inputs = caller.projection(bundle, root, loops, release, combined, helper)
    raw = (scalar / "report.json").read_bytes()
    check(digest(raw) == caller.PIN and json.loads(raw)["inputs"] == inputs,
          "wrong caller report or proof sources")
    return extension(before | previous)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("bundle", "dispatch", "loops", "release", "combined", "step", "caller"):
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
        check(digest(raw) == PIN, "wrong borrower report")
        archive = json.loads(raw)
    prior, new, audit, scan, vm, info = projection(
        args.bundle.resolve(), args.dispatch.resolve(), args.loops.resolve(), args.release.resolve(),
        args.combined.resolve(), args.step.resolve(), args.caller.resolve())
    print(len(prior), "parents and", len(new), "new modules.", flush=True)
    if args.archive:
        check(archive["inputs"] == info and archive["vm"] == EXPECTED and
              set(archive["reports"]) == set(new), "wrong borrower inputs or coverage")
        print("Matched both borrower routes and all 56 ordered claims. No Lean execution.")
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
    check(len(deps) == 3 and all(x.startswith("Verified ") for x in deps), "missing scan")
    name = PREFIX + "VM.lean"
    (tree / name).write_text(vm)
    outputs = machine.execute(tree, ["--run", name])
    check(outputs == EXPECTED, "wrong borrower controls")
    raw = flow.canonical(dict(inputs=info, reports=logs, assumptions=assumptions,
                              dependencies=deps, vm=outputs))
    (tree / "report.json").write_bytes(raw)
    print(*assumptions, *deps, *outputs, digest(raw), sep="\n")


if __name__ == "__main__":
    main()
