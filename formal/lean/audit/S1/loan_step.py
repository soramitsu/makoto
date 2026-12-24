"""Connect recognized step procedures to general direct-weight arithmetic and return semantics."""
import argparse
import json
from pathlib import Path

import loan_loops_receipt as parent

machine, flow = parent.machine, parent.flow
check, digest = parent.check, parent.digest
PREFIX = "LoanStep"
MODULES = [PREFIX + s for s in ("Syntax", "Arithmetic", "Reader", "Sound", "Bytes",
                                 "Earlier", "Latest", "")]
NS = parent.NS + "Step."
PIN = "7b831cd90ac6138c2cff6fc0ca98e87eb1c6ebea2c39dc56d42f85bad10ad4b7"
TARGETS = """elaborated refutation overflow assignment arithmetic inspect_iff read_iff refines
decode position applyStep checked original bytes caller badWeights alteredText run27 run29
matrices27 matrices29 releases""".split()
EXPECTED = [
    f"Verified positions {n-1} and {n}. Rejected 6 statement, 4 evidence and 3 Core edits."
    for n in (27, 29)]


def walk():
    req = [NS + name for name in (
        "origin", "expectedRow", "checkWeights", "generated", "elaborated", "Obligation",
        "sent", "matrices", "positive", "lower", "upper", "restored", "domain", "refutation",
        "overflow", "assignment", "arithmetic", "decode", "position", "applyStep", "checked",
        "original")]
    req += [parent.NS + name for name in ("named", "ordered", "inspect", "compile")]
    weights = "Makoto.S1.Bridge.LoanGoals.LoanWeights."
    family = parent.loops.family.NS
    req += [weights + "Sparse.refutes", "Makoto.S1.CoreVC.Native.ShortWire.verify",
            "Makoto.S1.CoreVC.Native.Example.kernel", family + ".Recognize.recognize_iff",
            family.removesuffix(".Canonical") + ".Contracts.step_post"]
    fixed = [NS + name for name in ("run27", "run29", "matrices27", "matrices29")]
    known = [parent.NS + n for n in ("oldCheck", "newCheck", "olderPlan", "latestPlan")]
    observed = [weights + "observed26", weights + "observed27", weights + "Released.observed28",
                weights + "Released.observed29"]
    no = [parent.NS + n for n in ("written27", "written29", "live27", "live29", "history", "paired")]
    no += [weights + "Released.valid28", weights + "Released.valid29",
           weights + "Released.run28", weights + "Released.run29", weights + "run26", weights + "run27",
           family + ".Infer.generate", family + ".Release.live", parent.issuance.NS + ".statements"]
    raw = [NS + "read", "Makoto.S1.CoreVC.Native.Verify.parse"]

    def vector(names):
        return "#[" + ",".join(chr(96) + n for n in names) + "]"

    cases = [("bytes", req + raw, no + fixed + known + observed),
             ("releases", req + fixed + known + observed, no)]
    rows = ",\n    ".join(f"({chr(96)}{NS}{key}, {vector(need)}, {vector(skip)})"
                          for key, need, skip in cases)
    pre, body = parent.walk().split("  for (root,need,skip) in #[", 1)
    tail = body.split("] do\n", 1)[1]
    return pre.replace("import " + parent.ROOT, "import " + PREFIX) + (
        "  for (root,need,skip) in #[" + rows + "] do\n" + tail)


def extension(prior):
    new = {n: (machine.HERE / (n + ".lean")).read_text() for n in MODULES}
    check(not prior.keys() & new.keys() and machine.closure(prior | new, [PREFIX]) == prior | new,
          "detached or colliding step module")
    audit = machine.scalar.verified.theorem_audit(
        MODULES, [NS + name for name in TARGETS], [PREFIX])
    scan = walk()
    vm = (machine.HERE / (PREFIX + "VM.lean")).read_text()
    info = dict(combined=parent.PIN, imports=machine.digests(prior), proof=machine.digests(new),
                scripts=machine.digests(dict(audit=audit, walk=scan, vm=vm)))
    return prior, new, audit, scan, vm, info


def projection(bundle, root, loops, release, combined):
    before, previous, _, _, _, inputs = parent.projection(bundle, root, loops, release)
    raw = (combined / "report.json").read_bytes()
    check(digest(raw) == parent.PIN and json.loads(raw)["inputs"] == inputs,
          "wrong combined report or proof sources")
    return extension(before | previous)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("bundle", "dispatch", "loops", "release", "combined"):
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
        args.bundle.resolve(), args.dispatch.resolve(), args.loops.resolve(), args.release.resolve(),
        args.combined.resolve())
    print(len(prior), "parents and", len(new), "new modules.", flush=True)
    if args.archive:
        raw = (args.archive / "report.json").read_bytes()
        check(digest(raw) == PIN and json.loads(raw)["inputs"] == info and
              json.loads(raw)["vm"] == EXPECTED, "wrong step report")
        print("Matched both helper applications, statements, weight checks and controls. No Lean execution.")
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
    check(len(deps) == 2 and all(x.startswith("Verified ") for x in deps), "missing scan")
    name = PREFIX + "VM.lean"
    (tree / name).write_text(vm)
    outputs = machine.execute(tree, ["--run", name])
    check(outputs == EXPECTED, "wrong step controls")
    raw = flow.canonical(dict(inputs=info, reports=logs, assumptions=assumptions,
                              dependencies=deps, vm=outputs))
    (tree / "report.json").write_bytes(raw)
    print(*assumptions, *deps, *outputs, digest(raw), sep="\n")


if __name__ == "__main__":
    main()
