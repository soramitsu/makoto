"""Check caller statements, operands, weights and execution for the two nested loop forms."""
import argparse
import json
from pathlib import Path

import loan_caller_rows as generator
import loan_step as step

machine, flow = step.machine, step.flow
check, digest = step.check, step.digest
parent = step.parent
PREFIX = "LoanCaller"
HAND = [PREFIX + s for s in ("Syntax", "Source", "Reader", "Sound", "Bytes", "")]
NS = parent.NS + "Caller."
PIN = "59f1a8fb83bed044265faad0eb5454e23e50f895589abf1691873530bc43bc54"
TARGETS = """complete reused replay refutation arithmetic inspect_iff read_iff refines
decode position invoices conclusion applies checked original bytes caller badWeights
alteredText cover suffix precedes run27 run29 alignment releases statementTruth projectedTruth published""".split()
PROOFS = ["valid_" + k for k in generator.KINDS]
POSITIONS = [(n, i) for n in (27, 29) for i in range(17, n - 1)]
CHARGES = [f"row{n}_{i}" for n, i in POSITIONS]
EXPECTED = [
    f"Verified {k} callers. Rejected {3*k+2} statement, {2*k} evidence and 3 Core edits."
    for k in (9, 11)]


def walk():
    req = [NS + name for name in (
        "origin", "site", "rules", "checkWeights", "generated", "Form", "sent", "matrices",
        "refutation", "arithmetic", "decode", "position", "invoices", "conclusion",
        "applies", "checked", "original", *PROOFS)]
    req += [step.NS + name for name in ("origin", "arithmetic", "checked")]
    req += [parent.NS + name for name in ("named", "ordered", "inspect", "compile", "viaTable")]
    weights = "Makoto.S1.Bridge.LoanGoals.LoanWeights."
    family = parent.loops.family.NS
    req += [weights + "Sparse.refutes", "Makoto.S1.CoreVC.Native.ShortWire.verify",
            "Makoto.S1.CoreVC.Native.Example.kernel", family + ".Recognize.recognize_iff",
            family + ".previous", family + ".Release.rules", family + ".Frames.family",
            family + ".Frames.strengthen", "Makoto.S1.Control.simulation"]
    fixed = [NS + name for name in ("run27", "run29", "precedes", "replay", *CHARGES)]
    known = [parent.NS + n for n in ("oldCheck", "newCheck", "olderPlan", "latestPlan")]
    known += [step.NS + n for n in ("run27", "run29")]
    observed = [weights + ("Released." if n == 29 else "") + key + str(i)
                for n, i in POSITIONS for key in ("observed", "run")]
    no = [parent.NS + n for n in (
        "written27", "written29", "live27", "live29", "takeProof", "history", "paired")]
    no += [weights + ("Released." if n == 29 else "Sparse.") + "valid" + str(i)
           for n in (27, 29) for i in range(17, n + 1)]
    no += [family + ".Infer.generate", family + ".Release.live", parent.issuance.NS + ".statements"]
    compare = [NS + "alignment", parent.NS + "scalar27", parent.NS + "scalar29"]
    raw = [NS + "read", "Makoto.S1.CoreVC.Native.Verify.parse"]

    def vector(names):
        return "#[" + ",".join(chr(96) + n for n in names) + "]"

    cases = [("bytes", req + raw, no + compare + fixed + known + observed),
             ("suffix", req + raw + [NS + "bytes", NS + "cover"], no + compare + fixed + known + observed),
             ("releases", req + fixed + known + observed, no + compare),
             ("published", req + fixed + known + observed + compare +
              [NS + n for n in ("statementTruth", "projectedTruth", "releases")], no)]
    rows = ",\n    ".join(f"({chr(96)}{NS}{key}, {vector(need)}, {vector(skip)})"
                          for key, need, skip in cases)
    pre, body = parent.walk().split("  for (root,need,skip) in #[", 1)
    tail = body.split("] do\n", 1)[1]
    return pre.replace("import " + parent.ROOT, "import " + PREFIX) + (
        "  for (root,need,skip) in #[" + rows + "] do\n" + tail)


def extension(prior):
    new = {n: (machine.HERE / (n + ".lean")).read_text() for n in HAND}
    generated = generator.all_files()
    check(not new.keys() & generated.keys(), "colliding generated modules")
    new.update(generated)
    check(not prior.keys() & new.keys() and machine.closure(prior | new, [PREFIX]) == prior | new,
          "detached or colliding caller module")
    audit = machine.scalar.verified.theorem_audit(
        sorted(new), [NS + name for name in TARGETS + PROOFS + CHARGES], [PREFIX])
    scan = walk()
    vm = (machine.HERE / (PREFIX + "VM.lean")).read_text()
    info = dict(step=step.PIN, imports=machine.digests(prior), proof=machine.digests(new),
                scripts=machine.digests(dict(audit=audit, walk=scan, vm=vm)))
    return prior, new, audit, scan, vm, info


def projection(bundle, root, loops, release, combined, helper):
    before, previous, _, _, _, inputs = step.projection(bundle, root, loops, release, combined)
    raw = (helper / "report.json").read_bytes()
    check(digest(raw) == step.PIN and json.loads(raw)["inputs"] == inputs,
          "wrong step report or proof sources")
    return extension(before | previous)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("bundle", "dispatch", "loops", "release", "combined", "step"):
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
        check(digest(raw) == PIN, "wrong caller report")
        archive = json.loads(raw)
    prior, new, audit, scan, vm, info = projection(
        args.bundle.resolve(), args.dispatch.resolve(), args.loops.resolve(), args.release.resolve(),
        args.combined.resolve(), args.step.resolve())
    print(len(prior), "parents and", len(new), "new modules.", flush=True)
    if args.archive:
        check(archive["inputs"] == info and archive["vm"] == EXPECTED and
              set(archive["reports"]) == set(new), "wrong caller inputs or coverage")
        print("Matched all 20 caller applications, statements, weight checks and controls. No Lean execution.")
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
    check(len(deps) == 4 and all(x.startswith("Verified ") for x in deps), "missing scan")
    name = PREFIX + "VM.lean"
    (tree / name).write_text(vm)
    outputs = machine.execute(tree, ["--run", name])
    check(outputs == EXPECTED, "wrong caller controls")
    raw = flow.canonical(dict(inputs=info, reports=logs, assumptions=assumptions,
                              dependencies=deps, vm=outputs))
    (tree / "report.json").write_bytes(raw)
    print(*assumptions, *deps, *outputs, digest(raw), sep="\n")


if __name__ == "__main__":
    main()
