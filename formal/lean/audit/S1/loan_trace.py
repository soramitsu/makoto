"""Replay the traced loan interpreter for the two typed Core releases."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import loan_counter_final as final
import loan_inner as inner
import loan_nested as nested

machine, check, digest = nested.machine, nested.check, nested.digest
control, loop, counter = nested.control, nested.control.loop, nested.counter
HERE = Path(__file__).resolve().parent
NS = final.DIRECT + "Traced."
MODULES = ["LoanTrace" + suffix for suffix in (
    "", "Calls", "Block", "Projection", "Derive", "Stack", "Sound", "History",
    "Exact", "Certified", "Nested", "Second")]
VM = "LoanTraceExercise.lean"
TARGETS = ("hidden", "sent", "fired", "exited", "staged", "stepped", "append", "atom",
           "straight", "common", "separate", "projects", "monitored", "original", "transfer",
           "unchanged", "extend", "earlier", "after_op", "after_block", "pop_keeps",
           "after_tick", "after_path", "safe", "stamp_length", "phase", "iterate", "finish",
           "init", "checks", "execution", "single", "number", "count", "certified",
           "service_model", "length_marks", "refresh", "positive", "inner_path",
           "nested_start", "nested_logs", "nested")
PIN = "ab6b6d0951cc89b95e991e5b9821a404f850ecdee85f2c2d5728195f153b15be"


def dependencies(root):
    required = [NS + key for key in ("safe", "transfer", "projects", "after_path",
                                     "stepped", "exited", "number")]
    required.extend(inner.NS + key for key in ("valid_event", "contents", "dispatch", "success"))
    required.append(final.SEQUENCE + "closed")
    excluded = [final.DIRECT + "count_result", "Makoto.S1.Bridge.LoanGoals.arithmetic",
                "Makoto.S1.CoreVC.Native.Example.CheckedMixed.replayed"]
    if root == "certified":
        required.extend([NS + "execution", control.STRUCTURED + "derive",
                         final.SEQUENCE + "verified", final.SEQUENCE + "same_program",
                         final.weights.NS + ".safe", final.LITERAL + "from_receipts"])
        required.extend(final.SEQUENCE + f"decoded{i}" for i in range(17, 25))
    else:
        required.extend([NS + "nested_logs", NS + "inner_path", NS + "service_model"])
        required.extend(control.STRUCTURED + "Nested." + key for key in (
            "projection", "nested_valid", "linked_services", "parsed"))
        excluded.extend([NS + "count", final.SEQUENCE + "verified"])

    def names(keys):
        return ",\n      ".join("`" + key for key in keys)

    return """
set_option maxHeartbeats 160000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut seen : NameSet := {}
  let mut todo := #[ROOT]
  repeat
    let some n := todo.back? | break
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some decl := env.find? n | throwError "missing declaration {n}"
    for dep in decl.getUsedConstantsAsSet do
      unless seen.contains dep do todo := todo.push dep
  for n in #[NEEDED] do
    unless seen.contains n do throwError "missing trace dependency {n}"
  for n in #[EXCLUDED] do
    if seen.contains n then throwError "unrelated verdict {n}"
""".replace("ROOT", names([NS + root])).replace("NEEDED", names(required)).replace("EXCLUDED", names(excluded))


def projection(bundle, combined, second, prefix, suffix):
    base, closing, _ = final.projection(bundle, combined, prefix, suffix)
    initial, control_modules, _, _ = nested.inputs(bundle, combined, second)
    modules = {name: (HERE / f"{name}.lean").read_text() for name in MODULES}
    exercise = (HERE / VM).read_text()
    common = {}
    for group in (base, closing, initial, control_modules,
                  inner.vacancy.extension()[0], inner.extension()[0]):
        for name, source in group.items():
            check(common.setdefault(name, source) == source, "ambiguous parent " + name)
    check(not common.keys() & modules.keys() and VM[:-5] not in common, "ambiguous new module")
    sources = machine.closure({**common, **modules, VM[:-5]: exercise}, [VM[:-5]])
    check(modules.keys() <= sources.keys(), "unreachable trace module")
    prior = {name: code for name, code in sources.items() if name in common}
    audit = machine.scalar.verified.theorem_audit(
        MODULES, [NS + key for key in TARGETS], [MODULES[-1]])
    audit += dependencies("certified") + dependencies("nested")
    return prior, modules, audit, exercise


def comparisons(data, lean):
    comparison, controls = {}, {}
    for kind, (_, raw, verify) in data.items():
        comparison[kind] = loop.compare(raw, lean[kind], verify)
        controls[kind] = loop.controls(raw, lean[kind], verify)
    return comparison, controls


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("bundle", "combined", "nested", "trace", "nested-trace", "rebase", "weights"):
        p.add_argument("--" + key, required=True, type=Path)
    p.add_argument("--trusted", type=Path, action="append", default=[],
                   help="trust earlier objects after matching all regenerated sources")
    p.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out", type=Path)
    mode.add_argument("--archive", type=Path)
    args = p.parse_args()
    check(not args.out or not args.out.exists(), "choose a new output directory")
    check(not args.archive or not args.trusted, "offline comparison cannot use compiled objects")
    prior, modules, audit, vm = projection(args.bundle, args.combined, args.nested, args.rebase, args.weights)
    data = dict(count=(args.combined, args.trace.read_bytes(), counter.check_trace),
                nested=(args.nested, args.nested_trace.read_bytes(), nested.trace))
    info = dict(prior=machine.digests(prior), modules=machine.digests(modules),
                auxiliary=machine.digests(dict(audit=audit, vm=vm)),
                releases=dict(count=counter.ARCHIVE, nested=nested.ARCHIVE))
    print(len(prior), "parent modules and", len(modules), "trace modules.", flush=True)
    if args.archive:
        raw = (args.archive / "report.json").read_bytes()
        check(digest(raw) == PIN, "unrecognized trace report")
        recorded = json.loads(raw)
        lean = {k: (args.archive / f"{k}.jsonl").read_bytes() for k in data}
        observed, mutations = comparisons(data, lean)
        check(recorded["inputs"] == info and recorded["comparison"] == observed and
              recorded["mutations"] == mutations, "changed projection, proof or differential")
        print("Matched both proofs and 1,022 recorded comparisons. No Lean execution.")
        return
    with TemporaryDirectory(prefix="loan-traced-") as tmp:
        work = Path(tmp).resolve()
        if args.trusted:
            machine.load_dependencies(work, args.trusted, prior)
            print("Trusting previously checked source-matched parent objects.", flush=True)
        else:
            machine.replay(work, prior, args.jobs)
        logs = machine.replay(work, modules, args.jobs)
        checked = machine.execute(work, ["--stdin"], audit)
        check(len(checked) == 1 and checked[0].startswith("Audited "), "missing assumption audit")
        print(*checked, flush=True)
        (work / VM).write_text(vm)
        lean = {}
        for kind, (folder, _, _) in data.items():
            print("Running 511 traced comparisons for", kind, flush=True)
            lines = machine.execute(work, ["--run", VM, kind, str((folder / "core.json").resolve())])
            lean[kind] = ("\n".join(lines) + "\n").encode()
    observed, mutations = comparisons(data, lean)
    result = dict(inputs=info, reports=logs, assumptions=checked, comparison=observed,
                  mutations=mutations, execution_refusals_per_fixture=6)
    args.out.mkdir()
    for kind in lean:
        (args.out / f"{kind}.jsonl").write_bytes(lean[kind])
    raw = machine.scalar.canonical(result)
    (args.out / "report.json").write_bytes(raw)
    print(observed, mutations, digest(raw))


if __name__ == "__main__":
    main()
