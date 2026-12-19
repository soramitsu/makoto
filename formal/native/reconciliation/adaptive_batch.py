#!/usr/bin/env python3
"""Bind the indexed Lean batch induction to released adaptive Core.

Use a fresh output directory and a trusted Lean 4.30.0. Rebuild the
Delta and path proofs from source. Check typed executable syntax before
composing the selector, row and loop proofs. The generated row module
discharges the RowLaw premise for each implementation. No compiler,
solver or proof script from the archive is executed.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path

if __package__:
    from . import adaptive_batch_rows, adaptive_core, adaptive_induction, adaptive_selector, delta_core as delta
else:
    import adaptive_batch_rows
    import adaptive_core
    import adaptive_induction
    import adaptive_selector
    import delta_core as delta

HERE = Path(__file__).resolve().parent
base = adaptive_induction.base
require, expect, source = delta.require, delta.expect, delta.source
BATCH, RECORD, SELECT = delta.BATCH, 21, 22
PRINTS = {
    "AdaptiveSelector": adaptive_selector.PRINTS["AdaptiveSelector"],
    "AdaptiveBatch": ("Batch.AdaptiveBatch",
                      "length reached fastEq slowEq invalid fallback selected agreement batch "
                      "readAt choice paths"),
    "AdaptiveBatchIdentity": ("Selector", ""),
    "AdaptiveBatchRows": ("Batch.AdaptiveBatch",
                          "residualLaw paymentLaw validLaw Original.originalLaw allRows releasedBatch"),
}


def adaptive_pattern(*, schedule="residual"):
    """Extend exactly the checked Delta grammar, never the candidate.

    The selector and its immutable copy occupy two fresh locals. Rename
    every subsequent definition and use, including both loop heads and
    bound tokens. Fn ids, field numbers and integer literals do not move.
    """
    pattern = delta.batch_pattern(schedule=schedule)
    cut = 37

    def shift(node):
        if isinstance(node, list):
            return [shift(v) for v in node]
        if isinstance(node, dict):
            return {k: (v + 2 if k in ("Copy", "dst", "local", "Index") and v >= cut else shift(v))
                    for k, v in node.items()}
        return node

    pattern.body = shift(pattern.body)
    pattern.locals[cut:cut] = [("Bool", False, False)] * 2
    fast = pattern.body[27]["If"]["then_block"]
    [loop] = [op["While"] for op in fast if "While" in op]
    [call] = [op["Call"] for op in loop["body"] if "Call" in op]
    expect("reference row", call["callee"], {"Fn": delta.ROW})
    call["callee"] = {"Fn": RECORD}
    call["args"].append({"Value": {"Copy": cut+1}})
    fast[:0] = [
        {"Call": {"callee": {"Fn": SELECT}, "args": [{"Shared": source.place(pattern.args[1])}],
                  "dst": cut, "ghost_args": []}},
        {"Let": {"dst": cut+1, "rv": {"Use": {"Copy": cut}}}},
    ]
    return "record_batch", source.OUTCOME, pattern, 0


def controls(program, pattern):
    """Exercise the syntax check directly, bypassing all digests and receipts."""
    rejected = []

    def edit(site, label, path, replacement):
        changed, sites = delta.count.copy_body(program, BATCH)
        target = sites[site]
        *keys, last = path.split(".")
        for key in keys:
            target = target[int(key) if key.isdigit() else key]
        last = int(last) if last.isdigit() else last
        require(target[last] != replacement, "empty control " + label)
        target[last] = replacement
        try:
            delta.check_function(changed, BATCH, pattern)
        except ValueError as exc:
            expect(label, str(exc), "reconciliation record_batch executable Core changed")
        else:
            raise ValueError("accepted changed batch: " + label)
        rejected.append(label)

    edit(36, "largerLimit", "Let.rv.Binary.rhs", source.integer(65536, source.SIZE))
    edit(42, "skipFirst", "Let.rv.Use", source.integer(1, source.SIZE))
    edit(43, "guardIndex", "Call.args.1.Value.Copy", 35)
    edit(45, "sampleFlags", "Call.args.0.Shared.local", 8)
    edit(46, "copyGuard", "Let.rv.Use.Copy", 36)
    edit(47, "wrongOpening", "Let.rv.Load.proj.0.Field", 0)
    edit(72, "wrongRemaining", "Let.rv.Binary.op", "Add")
    edit(73, "callee", "Call.callee.Fn", 20)
    edit(73, "passGuard", "Call.args.10.Value.Copy", 36)
    for site, op in delta.core.sites(program["fns"][BATCH]["body"]):
        if "BoundsCheck" in op:
            column = op["BoundsCheck"]["place"]["local"]
            other = {1: 8, 8: 1, 2: 3}.get(column, 2)
            edit(site, f"bound{site}", "BoundsCheck.place.local", other)
            edit(site, f"index{site}", "BoundsCheck.index.Copy", 9)
            edit(site+1, f"load{site}", "Let.rv.Load.local", other)
    for head, call, add in ((55, 73, 129), (161, 178, 219)):
        edit(head, f"pastEnd{head}", "Let.rv.Binary.op", "Le")
        edit(call, f"earlyPublish{call}", "Call.args.0.Mut.local", 0)
        edit(call+2, f"wrongExit{call}", "Let.rv.Binary.op", "Eq")
        edit(add, f"wrap{add}", "Let.rv.Binary.op", "AddWrap")
        edit(add+1, f"stall{add}", "Assign.src.Copy", 35)
    for status in (104, 158, 197, 236):
        edit(status, f"status{status}", "Let.rv.Struct.fields.1", source.integer(4, source.U8))
    for store in (96, 150, 183, 222):
        edit(store, f"publish{store}", "Assign.place.proj.0.Field", 1)
    require(len(set(rejected)) == len(rejected) == 75, "missing batch controls")
    return rejected


def project(program, previous, *, schedule="residual"):
    """Check the complete caller plus all unchanged helpers used by Delta."""
    for field in ("types", "package", "spec_fns"):
        expect("adaptive " + field, program[field], previous[field])
    # Keep the positive remaining count and enough(t, remaining)
    # declarations in correspondence with the Delta invocation as well.
    def preconditions(fn):
        return json.loads(source.canonical(fn["requires"]),
                          object_hook=lambda obj: {k: v for k, v in obj.items() if k != "span"})

    expected = preconditions(previous["fns"][delta.ROW])
    for fid in (adaptive_batch_rows.MIXED, RECORD):
        expect("adaptive row preconditions", preconditions(program["fns"][fid]), expected)
    table = delta.patterns()
    table.pop(delta.ROW)
    table[BATCH] = adaptive_pattern(schedule=schedule)
    sites = {pat[0]: delta.check_function(program, fid, pat) for fid, pat in table.items()}
    expect("batch sites", sites["record_batch"], 196)
    caller = program["fns"][BATCH]
    body = source.executable(caller["body"])
    return {"sites": sites, "executable_sha256": sha256(source.canonical(body)).hexdigest(),
            "controls": controls(program, table[BATCH])}


def inputs(machine, archive, *, schedule="residual"):
    previous, digest = delta.room.carry_core.read(archive / "delta-run/package")
    expect("Delta baseline", digest, delta.CORE)
    rows = adaptive_core.audit(machine, machine / "core-rows")
    variants = ["payment-first", "residual"]
    require(schedule in ("residual", "leading", "collected"), "unexpected load schedule")
    if schedule != "residual":
        variants.append(schedule)
    for name in variants:
        rows.update(adaptive_core.audit(machine, machine / name / "core-rows", names=(name,)))
    terms, projections = [], {}
    for name, report in rows.items():
        program, digest = delta.room.carry_core.read(machine / name / "package")
        expect("release bound to row proof", digest, report["core"])
        order = name if name in ("leading", "collected") else "residual"
        report["batch"] = project(program, previous, schedule=order)
        terms.append(adaptive_selector.reify(program))
        projections[name] = adaptive_batch_rows.terms(program)
        report["lean_terms_sha256"] = {key: sha256(term.encode()).hexdigest()
                                       for key, term in projections[name].items()}
    if schedule != "residual":
        # The schedule selects a distinct, exact caller grammar. It can
        # reuse the residual row theorem only after full term comparison.
        expect(schedule + " row terms", projections.pop(schedule), projections["residual"])
    require(len(set(terms)) == 1, "selectors differ")
    selector = f"""import AdaptiveSelector
namespace NiuePay.Selector
example : ({terms[0]} : Program) = released := by rfl
end NiuePay.Selector
"""
    return rows, {"AdaptiveBatchIdentity": selector.encode(),
                  "AdaptiveBatchRows": adaptive_batch_rows.generate(projections)}


def _modules(generated):
    return {name: generated[name] if name in generated else (HERE / (name + ".lean")).read_bytes()
            for name in PRINTS}


def build(machine, archive, out, lean_bin, *, schedule="residual"):
    require(not out.exists(), "use a fresh output directory")
    rows, generated = inputs(machine, archive, schedule=schedule)
    prev = adaptive_induction.build(archive, out, lean_bin)
    modules = _modules(generated)
    for name, text in modules.items():
        (out / (name + ".lean")).write_bytes(text)
    result = base.verify.prove(modules, {}, out.resolve(), lean_bin.resolve())
    expect("Lean version", result["lean"], prev["lean"])
    return _report(rows, modules, prev, out)


def _report(rows, modules, prev, out):
    checked = {}
    for name, text in modules.items():
        require((out / (name + ".lean")).read_bytes() == text, name + " source differs")
        checked[name] = {
            "sha256": {ext: base.mixes.digest(out / (name + "." + ext)) for ext in ("lean", "olean", "log")},
            "theorems": base.count_verify.checked(name, out, prints=PRINTS),
        }
    report = {"lean": prev["lean"], "delta_core": prev["delta_core"],
              "induction_sha256": base.mixes.digest(out / "adaptive-induction.json"),
              "releases": rows, "modules": checked, "total_modules": prev["total_modules"] + len(checked),
              "total_reports": prev["total_reports"] + sum(len(m["theorems"]) for m in checked.values()),
              "trust": ["Typed Core projection, trusted archive identities and native release checks",
                        "Python projection to Lean. Independent LRAT replay is an additional check",
                        "Typed stable columns, independent of physical layout",
                        "Machine path agreement additionally assumes Adaptive.Equations and sample permutation"]}
    (out / "adaptive-batch.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("machine", "archive", "output", "lean-bin"):
        parser.add_argument("--" + option, type=Path, required=True)
    args = parser.parse_args()
    result = build(args.machine, args.archive, args.output, args.lean_bin)
    print("Releases", ", ".join(result["releases"]))
    print("Checked modules", result["total_modules"], "dependency reports", result["total_reports"])
    print("Trust assumptions in", args.output / "adaptive-batch.json")


if __name__ == "__main__":
    main()
