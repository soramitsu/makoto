"""Infer counter rules from decoded contracts, helper execution and body checks."""
import argparse
import json
from pathlib import Path

import loan_canonical_frames as frames

family, machine, flow = frames.family, frames.machine, frames.flow
digest, check = frames.digest, frames.check
MODULES = ["LoanCanonicalInfer", "LoanCanonicalRules", "LoanCanonicalRulesApplied"]
PIN = "b535fcb31697deede13e62b48840a8e65cfbbed4897f047daf23052c74894827"
EXPECTED = ["Accepted a decoded counter and rejected 11 changes."] * 2 + [
    "Accepted seven synthetic bodies."]


def walk():
    """Check proof dependencies of the second real application in isolation."""
    ns = family.NS + "."
    setup = family.nested.control.STRUCTURED + "Nested."
    need = [ns + x for x in (
        "Infer.generate", "Infer.advance", "Infer.effect", "Infer.initial", "Infer.stopped",
        "Infer.all_schedules", "Infer.latest_test", "Frames.family", "Frames.strengthen",
        "Release.linked", "Release.parsed", "Release.declared_step", "normalized", "valid")]
    need.append(setup + "Contracts.step_post")
    omit = [ns + x for x in (
        "Release.live", "Release.inventory", "Release.runs", "previous", "realizable", "witness")]
    omit.extend((setup + "nested_valid", setup + "Contracts.nested_post",
                 flow.binding.claims.MATH + ".arithmetic"))

    def vector(items):
        return ",".join(chr(96) + n for n in items)

    return """import Lean
import LoanCanonicalRulesApplied
open Lean
set_option maxHeartbeats 200000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let required := #[REQUIRED]
  let excluded := #[EXCLUDED]
  let mut seen : NameSet := {}
  let mut q := [ROOT]
  for _ in [:1000000] do
    let key :: tail := q | break
    q := tail
    if seen.contains key then continue
    let some decl := env.find? key | throwError "unknown declaration {key}"
    seen := seen.insert key
    for dep in decl.getUsedConstantsAsSet do
      unless seen.contains dep do q := dep :: q
  unless q.isEmpty do throwError "incomplete dependency scan"
  for n in required do
    unless seen.contains n do throwError "missing dependency {n}"
  for n in excluded do
    unless env.contains n do throwError "missing control {n}"
    if seen.contains n then throwError "unexpected dependency {n}"
  logInfo m!"Verified {required.size} required dependencies and {excluded.size} exclusions."
""".replace("ROOT", vector([ns + "Infer.latest_result"])).replace(
        "REQUIRED", vector(need)).replace("EXCLUDED", vector(omit))


def projection(bundle, root):
    parents, extra, previous = frames.projection(bundle, root)
    raw = (root / "canonical-frames/report.json").read_bytes()
    check(digest(raw) == frames.PIN, "wrong frames report")
    check(json.loads(raw)["inputs"] == dict(
        cold=frames.cold.PIN, canonical=family.PIN, imports=machine.digests(parents),
        proof=machine.digests(extra), audit=digest(previous.encode())), "changed frame proofs")
    prior = parents | extra
    new = {name: (family.HERE / (name + ".lean")).read_text() for name in MODULES}
    check(not prior.keys() & new.keys() and
          machine.closure(prior | new, [MODULES[-1]]) == prior | new, "wrong proof closure")
    targets = ("exact_test", "initial", "stopped", "effect", "advance", "generate", "all_schedules",
               "from_bytes", "earlier_promises", "new_promises", "earlier_test", "latest_test",
               "earlier_result", "latest_result", "all_tests", "every", "too_short", "wrong_tree")
    audit = machine.scalar.verified.theorem_audit(
        MODULES, [family.NS + ".Infer." + t for t in targets], [MODULES[-1]])
    vm = (family.HERE / "LoanCanonicalRulesVM.lean").read_text()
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
    info = dict(frame=frames.PIN, imports=machine.digests(parents), proof=machine.digests(new),
                scripts=machine.digests(dict(audit=audit, walk=scan, vm=vm)))
    print(len(parents), "parents and three modules.", flush=True)
    if args.archive:
        raw = (args.archive / "report.json").read_bytes()
        check(digest(raw) == PIN and json.loads(raw)["inputs"] == info and
              json.loads(raw)["vm"] == EXPECTED, "wrong derivation report")
        print("Matched the rule derivation and decoded controls. No Lean execution.")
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
    check(len(deps) == 1 and deps[0].startswith("Verified "), "missing scan")
    name = "LoanCanonicalRulesVM.lean"
    (tree / name).write_text(vm)
    outputs = machine.execute(tree, ["--run", name, str(root / "nested/core.json"),
                                    str(root / "canonical/release/core.json")])
    check(outputs == EXPECTED, "wrong decoded controls")
    raw = flow.canonical(dict(inputs=info, reports=logs, assumptions=assumptions,
                              dependencies=deps, vm=outputs))
    (tree / "report.json").write_bytes(raw)
    print(*assumptions, *deps, digest(raw))


if __name__ == "__main__":
    main()
