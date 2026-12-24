"""Recognize the grouped counter family directly from canonical Core bytes."""
import argparse
import json
from pathlib import Path

import loan_canonical_rules as rules

family, machine, flow = rules.family, rules.machine, rules.flow
digest, check = rules.digest, rules.check
MODULES = ["LoanRecognize" + n for n in (
    "Interface", "Shape", "", "Witness", "Cases", "Bytes", "Refuse")]
TARGETS = (
    "sameTypes_iff", "sameGraph_iff", "connected_iff", "recover", "capacity", "budget", "body",
    "same_code", "recognize_iff", "sound", "found", "extra_flags", "signed", "accepted", "all",
    "every", "unchanged", "first", "second", "earlier", "latest", "tree_iff", "checked", "bytes",
    "unique", "older", "newer", "two_releases", "disconnected", "changed_entry", "altered_step",
    "altered_count", "refuses_service", "refuses_graph")
NS = family.NS + ".Recognize."
PIN = "4f6fcf19f826ca2d430876f79c5f114f29e9bd87f902edbff1f485bcab6ea691"
REFUSED = "Rejected 4 octet edits, 22 Core edits, 5 unchanged candidates."
OUTPUTS = ["19581 bytes, syntax fuel 13, 2 temporaries.", REFUSED,
           "20200 bytes, syntax fuel 16, 3 temporaries.", REFUSED,
           "Inferred 10 synthetic bodies."]
FILES = ("nested/core.json", "canonical/release/core.json")


def walk():
    """Compare the dependency sets of the general byte reader and the two real applications."""
    parent = family.NS + "."
    before = family.nested.control.STRUCTURED + "Nested."
    both = [NS + x for x in ("checked", "tree_iff", "connected_iff", "sameGraph_iff",
                              "sameTypes_iff", "extract", "guess", "signatures", "sound")]
    both.extend(parent + x for x in ("Infer.from_bytes", "Infer.generate", "Infer.effect",
                                     "Frames.family", "normalized"))
    both.extend(["Windows.CoreBytes.Projected.unique", "Makoto.S1.Schema.decode"])
    omit = [parent + x for x in ("Release.live", "Release.inventory", "Release.runs",
                                  "Release.linked", "Release.layout", "Release.parsed",
                                  "Infer.earlier_result", "Infer.latest_result", "witness")]
    omit.extend(before + x for x in ("linked_services", "parsed"))
    raw = [NS + "readBytes", "Makoto.S1.CoreVC.Native.Verify.parse",
           "Makoto.S1.CoreVC.Native.Verify.packBytes"]
    applications = [NS + x for x in ("older", "newer", "earlier", "latest", "unchanged")]
    applications.extend([parent + "Release.encoded", parent + "Release.received",
                         before + "encoded", before + "decoded"])

    def array(names):
        return "#[" + ",".join(chr(96) + name for name in names) + "]"

    pairs = [(NS + "bytes", both + raw, omit + applications),
             (NS + "two_releases", both + applications, omit)]
    cases = ",\n    ".join(f"({chr(96)}{name}, {array(need)}, {array(excluded)})"
                            for name, need, excluded in pairs)
    return """import Lean
import LoanRecognizeRefuse
open Lean
set_option maxHeartbeats 400000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  for (root,need,excluded) in #[CASES] do
    let mut seen : NameSet := {}
    let mut work := [root]
    for _ in [:1000000] do
      let key :: tail := work | break
      work := tail
      if seen.contains key then continue
      let some decl := env.find? key | throwError "unknown dependency {key}"
      seen := seen.insert key
      for dep in decl.getUsedConstantsAsSet do
        unless seen.contains dep do work := dep :: work
    unless work.isEmpty do throwError "incomplete dependency scan"
    for n in need do
      unless seen.contains n do throwError "missing dependency {n}"
    for n in excluded do
      unless env.contains n do throwError "unknown exclusion {n}"
      if seen.contains n then throwError "unexpected dependency {n}"
    logInfo m!"Verified {need.size} dependencies and {excluded.size} exclusions for {root}."
""".replace("CASES", cases)


def projection(bundle, root):
    parents, old, audit, scan, vm = rules.projection(bundle, root)
    raw = (root / "canonical-rules/report.json").read_bytes()
    check(digest(raw) == rules.PIN, "wrong rule derivation report")
    expected = dict(frame=rules.frames.PIN, imports=machine.digests(parents),
                    proof=machine.digests(old),
                    scripts=machine.digests(dict(audit=audit, walk=scan, vm=vm)))
    check(json.loads(raw)["inputs"] == expected, "changed rule derivation")
    prior = parents | old
    new = {name: (family.HERE / (name + ".lean")).read_text() for name in MODULES}
    check(not prior.keys() & new.keys() and
          machine.closure(prior | new, [MODULES[-1]]) == prior | new, "wrong proof closure")
    audit = machine.scalar.verified.theorem_audit(
        MODULES, [NS + name for name in TARGETS], [MODULES[-1]])
    vm = (family.HERE / "LoanRecognizeVM.lean").read_text()
    return prior, new, audit, walk(), vm


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("bundle", "dispatch"):
        p.add_argument("--" + key, type=Path, required=True)
    p.add_argument("--checked", action="append", type=Path, default=[],
                   help="trust the supplied object trees after matching regenerated sources")
    p.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive", type=Path)
    mode.add_argument("--work", type=Path)
    args = p.parse_args()
    check(not args.archive or not args.checked, "offline comparison takes no objects")
    check(not args.work or not args.work.exists(), "use a fresh directory")
    root = args.dispatch.resolve()
    parents, new, audit, scan, vm = projection(args.bundle.resolve(), root)
    info = dict(rules=rules.PIN, imports=machine.digests(parents), proof=machine.digests(new),
                scripts=machine.digests(dict(audit=audit, walk=scan, vm=vm)),
                core={f: digest((root / f).read_bytes()) for f in FILES})
    print(len(parents), "parents and", len(new), "new modules.", flush=True)
    if args.archive:
        raw = (args.archive / "report.json").read_bytes()
        check(digest(raw) == PIN and json.loads(raw)["inputs"] == info and
              json.loads(raw)["vm"] == OUTPUTS, "wrong recognition report")
        print("Matched the recognizer, proofs and both Core files. No Lean execution.")
        return
    tree = args.work.resolve()
    tree.mkdir()
    if args.checked:
        machine.load_dependencies(tree, [d.resolve() for d in args.checked], parents)
        print("Trusting earlier objects with matching regenerated sources.", flush=True)
    else:
        machine.replay(tree, parents, args.jobs)
    logs = machine.replay(tree, new, 1)
    assumptions = machine.execute(tree, ["--stdin"], audit)
    check(len(assumptions) == 1 and assumptions[0].startswith("Audited "), "missing audit")
    deps = machine.execute(tree, ["--stdin"], scan)
    check(len(deps) == 2 and all(x.startswith("Verified ") for x in deps), "missing scan")
    name = "LoanRecognizeVM.lean"
    (tree / name).write_text(vm)
    paths = []
    for rel in FILES:
        data = (root / rel).read_bytes()
        check(digest(data) == info["core"][rel], "changed Core file during replay")
        target = tree / rel
        target.parent.mkdir(exist_ok=True, parents=True)
        target.write_bytes(data)
        paths.append(str(target))
    outputs = machine.execute(tree, ["--run", name, *paths])
    check(outputs == OUTPUTS, "wrong recognition controls")
    raw = flow.canonical(dict(inputs=info, reports=logs, assumptions=assumptions,
                              dependencies=deps, vm=outputs))
    (tree / "report.json").write_bytes(raw)
    print(*assumptions, *deps, digest(raw), sep="\n")


if __name__ == "__main__":
    main()
