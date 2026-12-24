"""Read loop annotations and prove their execution meaning on recognized Core."""
import argparse
import json
from pathlib import Path

import loan_recognize as base

machine, flow, family = base.machine, base.flow, base.family
digest, check = base.digest, base.check
MODULES = ["LoanLoops" + name for name in (
    "Logic", "Grouped", "Inner", "Outer", "Stack", "Tags", "Source", "Paths", "Coverage",
    "Bytes", "Releases", "Controls")]
NS = family.NS + ".LoopCheck."
PIN = "62e3aeaefdc03ccfcb6205911fc72ea499368fdc9d53192a09206c501912289a"
TARGETS = """verify_iff sound tree_iff certified bytes refines returns_same iteration boundary
measured pop_tags within origin unwind preserve reached location source expanded checked typed
read_earlier read_newer old_sites new_sites old_ok new_ok both live test_eq operational loop_single
loop_combine loop_branch loop_rearrange loop_group loop_inside loop_normalized typed_but_wrong
previous_passes now_refused refuses unmarked inner_loop sequence_ok choice_ok family starts
rank_eq visits all_ranks""".split()
EXPECTED = [
    "Read 19581 bytes at [(3, 4), (9, 7)] and rejected both changed lengths.",
    "Read 20200 bytes at [(3, 4), (12, 8)] and rejected both changed lengths.",
    "Rejected 30 canonical Core edits admitted by the earlier operational recognizer.",
    "Accepted 10 annotated programs with 34 loops and refused all unmarked versions."]


def edits(data):
    """Change only loop metadata. Every candidate must still pass the old recognizer."""
    out = {}

    def encode(tree):
        return json.dumps(tree, separators=(",", ":"), ensure_ascii=False).encode()

    check(encode(json.loads(data)) == data, "changed Core serialization")

    def visit(block):
        for statement in block:
            kind = statement["kind"]
            if "While" in kind:
                yield statement
                yield from visit(kind["While"]["body"])
            elif "If" in kind:
                for branch in ("then_block", "else_block"):
                    yield from visit(kind["If"][branch])

    for pos in (0, 1):
        for edit in ("missing", "extra", "origin", "bad_sum", "no_rank", "bad_rank", "rank_type"):
            tree = json.loads(data)
            loops = list(visit(tree["fns"][9]["body"]))
            check(len(loops) == 2, "unexpected control tree")
            loop = loops[pos]["kind"]["While"]
            inv, rank = loop["invariants"], loop["decreases"]
            if edit == "missing":
                inv.clear()
            elif edit == "extra":
                inv.append(inv[0])
            elif edit == "origin":
                inv[0]["origin"] = "Intrinsic"
            elif edit == "bad_sum":
                inv[0]["prop"]["kind"]["Binary"][1]["kind"]["Binary"][0] = "Sub"
            elif edit == "no_rank":
                rank.clear()
            elif edit == "bad_rank":
                rank[0]["kind"]["Lift"]["kind"]["Local"] = 0 if pos == 0 else 2
            elif edit == "rank_type":
                rank[0]["ty"] = {"Int": "U8"}
            out[f"{pos}-{edit}"] = encode(tree)
    tree = json.loads(data)
    first, second = visit(tree["fns"][9]["body"])
    second["site"] = first["site"]
    out["duplicate-site"] = encode(tree)
    check(len(set(out.values()) | {data}) == 16, "missing or ineffective edit")
    return out


def walk():
    required = [NS + n for n in (
        "certified", "sound", "source", "measured", "location", "expanded", "origin",
        "reached", "preserve", "unwind", "boundary", "iteration", "operational",
        "returns_same", "all_ranks", "starts", "visits", "family", "inner_loop", "checked",
        "loop_normalized", "aligned", "writtenAs", "collect")]
    required += [base.NS + "connected_iff", family.NS + ".Infer.generate",
                 family.nested.control.STRUCTURED + "Nested.Contracts.annotations",
                 "Makoto.S1.Control.simulation", "Windows.CoreBytes.Projected.unique"]
    excluded = [family.NS + "." + n for n in (
        "Release.inventory", "Release.runs", "Release.live", "Release.linked", "witness")]
    excluded += [NS + n for n in ("unmarked", "previous_passes", "now_refused")]
    examples = [NS + n for n in ("old_ok", "new_ok", "read_earlier", "read_newer")]
    examples += [base.NS + "earlier", base.NS + "latest"]
    raw = [NS + "readBytes", "Makoto.S1.CoreVC.Native.Verify.parse",
           "Makoto.S1.CoreVC.Native.Verify.packBytes"]

    def vector(names):
        return "#[" + ",".join(chr(96) + n for n in names) + "]"

    cases = [("bytes", required + raw, excluded + examples),
             ("both", required + examples, excluded)]
    rows = ",\n    ".join(f"({chr(96)}{NS}{key}, {vector(need)}, {vector(skip)})"
                            for key, need, skip in cases)
    return """import Lean
import LoanLoopsControls
open Lean
set_option maxHeartbeats 400000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  for (root,need,skip) in #[CASES] do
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
    for n in skip do
      unless env.contains n do throwError "unknown exclusion {n}"
      if seen.contains n then throwError "unexpected dependency {n}"
    logInfo m!"Verified {need.size} dependencies and {skip.size} exclusions for {root}."
""".replace("CASES", rows)


def projection(bundle, root):
    parents, old, audit, scan, vm = base.projection(bundle, root)
    raw = (root / "recognize/report.json").read_bytes()
    check(digest(raw) == base.PIN, "wrong original recognition report")
    cores = {name: (root / name).read_bytes() for name in base.FILES}
    expected = dict(rules=base.rules.PIN, imports=machine.digests(parents),
                    proof=machine.digests(old), core={k: digest(v) for k, v in cores.items()},
                    scripts=machine.digests(dict(audit=audit, walk=scan, vm=vm)))
    check(json.loads(raw)["inputs"] == expected, "changed recognition proof or Core")
    before = parents | old
    new = {name: (family.HERE / (name + ".lean")).read_text() for name in MODULES}
    check(not before.keys() & new.keys() and
          machine.closure(before | new, [MODULES[-1]]) == before | new, "wrong proof closure")
    audit = machine.scalar.verified.theorem_audit(
        MODULES, [NS + name for name in TARGETS], [MODULES[-1]])
    vm = (family.HERE / "LoanLoopsVM.lean").read_text()
    changed = {f"edits/{i}-{k}.json": v for i, data in enumerate(cores.values())
               for k, v in edits(data).items()}
    return before, new, audit, walk(), vm, cores | changed


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("bundle", "dispatch"):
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
    prior, new, audit, scan, vm, data = projection(args.bundle.resolve(), args.dispatch.resolve())
    info = dict(recognize=base.PIN, imports=machine.digests(prior), proof=machine.digests(new),
                scripts=machine.digests(dict(audit=audit, walk=scan, vm=vm)),
                core={k: digest(v) for k, v in data.items()})
    print(len(prior), "parents and", len(new), "new modules.", flush=True)
    if args.archive:
        raw = (args.archive / "report.json").read_bytes()
        check(digest(raw) == PIN and json.loads(raw)["inputs"] == info and
              json.loads(raw)["vm"] == EXPECTED, "wrong loop report")
        print("Matched loop proofs, both Core files and 30 edits. No Lean execution.")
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
    name = "LoanLoopsVM.lean"
    (tree / name).write_text(vm)
    for rel, body in data.items():
        target = tree / rel
        target.parent.mkdir(exist_ok=True, parents=True)
        target.write_bytes(body)
    outputs = machine.execute(tree, ["--run", name, *data])
    check(outputs == EXPECTED, "wrong annotation controls")
    raw = flow.canonical(dict(inputs=info, reports=logs, assumptions=assumptions,
                              dependencies=deps, vm=outputs))
    (tree / "report.json").write_bytes(raw)
    print(*assumptions, *deps, digest(raw), sep="\n")


if __name__ == "__main__":
    main()
