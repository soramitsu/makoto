"""Check equality of traced execution for all legal writeback schedules."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import loan_trace as trace

machine, check, digest = trace.machine, trace.check, trace.digest
NS = trace.NS + "Order."
MODULES = ("LoanOrder", "LoanOrderStack", "LoanOrderFuel", "LoanOrderUniform", "LoanOrderReleased")
TARGETS = ("typed", "dispatch_order", "exit_order", "step_order", "operation", "straight",
           "tick", "path", "unique", "start", "budget", "terminal", "identical", "rerun",
           "uniform", "checked", "count", "nested")
PIN = "29ae8a86d34fd8f94ac23dc15ae21edfb70a351f077120bcc85b792ce8ad85b1"


def dependencies():
    need = [NS + key for key in ("typed", "dispatch_order", "step_order", "exit_order",
                                  "tick", "path", "budget", "rerun", "identical", "uniform")]
    keys = ",\n      ".join("`" + key for key in need)
    return """
set_option maxHeartbeats 160000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  for root in #[ROOTS] do
    let mut seen : NameSet := {}
    let mut todo := #[root]
    repeat
      let some n := todo.back? | break
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some decl := env.find? n | throwError "missing declaration {n}"
      for dep in decl.getUsedConstantsAsSet do
        unless seen.contains dep do todo := todo.push dep
    for n in #[NEEDED] do
      unless seen.contains n do throwError "missing schedule dependency {n} from {root}"
""".replace("ROOTS", ", ".join("`" + NS + name for name in ("count", "nested", "checked"))).replace("NEEDED", keys)


def projection(bundle, combined, nested, prefix, suffix):
    prior, traced, _, _ = trace.projection(bundle, combined, nested, prefix, suffix)
    parents = {**prior, **traced}
    modules = {name: (trace.HERE / f"{name}.lean").read_text() for name in MODULES}
    check(not parents.keys() & modules.keys(), "ambiguous order module")
    all_modules = machine.closure({**parents, **modules}, [MODULES[-1]])
    check(set(all_modules) == parents.keys() | modules.keys(), "unreachable module")
    audit = machine.scalar.verified.theorem_audit(
        MODULES, [NS + key for key in TARGETS], [MODULES[-1]]) + dependencies()
    return parents, modules, audit


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("bundle", "combined", "nested", "rebase", "weights"):
        p.add_argument("--" + key, required=True, type=Path)
    p.add_argument("--trusted", type=Path, action="append", default=[],
                   help="trust earlier objects after matching all regenerated sources")
    p.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive", type=Path)
    mode.add_argument("--out", type=Path)
    args = p.parse_args()
    check(not args.out or not args.out.exists(), "choose a new output directory")
    check(not args.archive or not args.trusted, "offline comparison cannot use compiled objects")
    prior, modules, audit = projection(args.bundle, args.combined, args.nested, args.rebase, args.weights)
    info = dict(prior=machine.digests(prior), modules=machine.digests(modules),
                audit=digest(audit.encode()), releases=dict(count=trace.counter.ARCHIVE,
                                                          nested=trace.nested.ARCHIVE))
    print(len(prior), "parent modules and", len(modules), "schedule modules.", flush=True)
    if args.archive:
        raw = (args.archive / "report.json").read_bytes()
        check(digest(raw) == PIN, "unrecognized schedule report")
        check(json.loads(raw)["inputs"] == info, "changed proofs or release")
        print("Matched both schedule proofs and inputs. No Lean execution.")
        return
    with TemporaryDirectory(prefix="loan-order-") as tmp:
        work = Path(tmp).resolve()
        if args.trusted:
            machine.load_dependencies(work, args.trusted, prior)
            print("Trusting previously checked source-matched parent objects.", flush=True)
        else:
            machine.replay(work, prior, args.jobs)
        logs = machine.replay(work, modules, args.jobs)
        checked = machine.execute(work, ["--stdin"], audit)
        check(len(checked) == 1 and checked[0].startswith("Audited "), "missing assumption audit")
    args.out.mkdir()
    raw = machine.scalar.canonical(dict(inputs=info, reports=logs, assumptions=checked))
    (args.out / "report.json").write_bytes(raw)
    print(*checked, digest(raw))


if __name__ == "__main__":
    main()
