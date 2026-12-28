"""Independently replay typed aggregates and the extended S1 package census."""
import argparse
import gzip
import json
from pathlib import Path

import combined
import loan_lengths

machine, scalar, check, digest = combined.machine, combined.scalar, combined.check, combined.digest
S1, NATIVE, within = combined.S1, combined.NATIVE, combined.within
A = S1 + "Aggregate."
B = S1 + "Loans.Nested.Borrow."
E = NATIVE + "Extended."
P = "Aggregate"
MODULES = [P] + [P + suffix for suffix in """
Fields Rows Direct Replay Raw Coverage Inputs Chains Semantics Ledger Boundary
""".split()]
ENDPOINTS = [P + "Boundary", P + "Raw"]
TARGETS = within(A, """
Scope.bound Scope.returned distinct Direct.coordinate Direct.score Direct.contradictionRows
Direct.establishes selected replayed every Raw.valid Raw.every starts procedures main witness
Chains.facts Chains.performed Chains.accepted Chains.origin Chains.run Chains.total
verified ledger prefixes ordinary
""") + within(E, "dispatched sound excludes unsupported")
PIN = "a76a1c0c2914e0393d89eba213eeb49ca20a034ac1dde56a8e5506c0360ffb75"
SKIP = {"dispatch/" + k for k in ("canonical/release", "combined", "nested")}
SAMPLES = {"dispatch/" + k: n for k, n in combined.CENSUS["dispatch"].items() if "dispatch/" + k not in SKIP}
VMS = [P + "VM.lean", P + "CensusVM.lean"]


def walk():
    def vector(xs):
        return "#[" + ",".join(chr(96) + name for name in xs) + "]"

    arms = within(NATIVE, "Combined.General.declarations Combined.General.sound OpenCore.sound Combined.sound")
    execution = within(A, "procedures starts main witness Chains.total Chains.run Chains.accepted Chains.performed")
    execution += within(B, "Forward.sound Lengths.store Lengths.advanced Sequence.conclude Sequence.simulate")
    receipt = within(A, "generate leaf checkTicket selected replayed every Direct.establishes Direct.score")
    receipt += within(B + "Sequence.Certificates.", "kernel contents refutes")
    safe = within(S1, "Observation.complete Observation.progress Observation.Fills.observations sound Correct")
    sealed = within(A, "Raw.every Raw.valid") + within(NATIVE, "Example.kernel")
    cases = [
        (A + "Direct.establishes", within(A, "Direct.contradictionRows Direct.score Direct.coordinate"), sealed + arms),
        (A + "Raw.every", within(A, "Raw.valid selected Raw.read") + receipt[-3:-1], arms),
        (A + "verified", execution, arms + sealed),
        (A + "ledger", execution + receipt, arms + sealed),
        (E + "sound", arms + execution + receipt + safe + within(A, "ledger prefixes"), sealed),
        (E + "unsupported", [E + "sound", A + "ordinary"], sealed),
    ]
    rows = ",\n    ".join(f"({chr(96)}{key}, {vector(need)}, {vector(skip)})" for key, need, skip in cases)
    head, body = combined.scalar_parent.walk().split("  for (root,need,skip) in #[", 1)
    return head.replace("import OpenCore", "\n".join("import " + name for name in ENDPOINTS)) + (
        "  for (root,need,skip) in #[" + rows + "] do\n" + body.split("] do\n", 1)[1])


def folders(args):
    return (combined.folders(args)
            | {"fixtures/" + k: args.bundle / "mixed/fixtures" / k for k in combined.CENSUS["fixtures"]}
            | {"dispatch/" + k: args.dispatch / k for k in combined.CENSUS["dispatch"]})


def inventory(args):
    data = {}
    for key, root in folders(args).items():
        raw = (root / "core.json").read_bytes()
        names = sorted((root / "arith.evidence").iterdir())
        kind = "aggregate" if key.startswith("dispatch/") else (
            "scalar" if key.split("/")[0] in {"scalar", "fixtures"} else "ownership")
        data[key] = dict(route=kind, accepted=key not in SKIP, core=digest(raw),
                         functions=len(json.loads(raw)["fns"])-5, receipts=len(names),
                         ofuda=digest((root / "arith.ofuda").read_bytes()),
                         payloads={f.name: digest(f.read_bytes()) for f in names})
    check(len(data) == 37, "package count changed")
    for ok, packages, rows, count, distinct in [(True, 34, 93, 193, 165), (False, 3, 21, 80, 80)]:
        selected = [x for x in data.values() if x["accepted"] == ok]
        check(len(selected) == len({x["core"] for x in selected}) ==
              len({x["ofuda"] for x in selected}) == packages, "unexpected duplicate package")
        check(sum(x["functions"] for x in selected) == rows and
              sum(x["receipts"] for x in selected) == count and
              len({b for x in selected for b in x["payloads"].values()}) == distinct, "coverage changed")
    return data


def production(args):
    def observed(name):
        return json.loads(gzip.decompress((args.dispatch / name / "observed.json.gz").read_bytes()))

    traces = observed("lengths")
    traces["Forward"] = observed("forward")
    result = {}
    for key, count in SAMPLES.items():
        root = args.dispatch / key.removeprefix("dispatch/")
        rows = json.loads((root / "inventory.json").read_bytes())
        check(len(rows["goals"]) == count and rows["rules"] == 2, "different rule inventory")
        files = {"definitions.txt": (root / "definitions.txt").read_bytes()}
        for goal, trace in zip(rows["goals"], traces[root.name], strict=True):
            name = goal["id"]
            text = goal.pop("statement")
            check(name == trace["id"] and text == trace["statement"] and
                  goal["digest"] == trace["digest"], "production declaration differs")
            files[name] = text.encode()
            branches = [[[loan_lengths.obs.mixed.dag.integer(x) for x in r] for r in b]
                        for b in trace["branches"]]
            files[name + ".json"] = json.dumps(branches).encode()
        files["syntax.json"] = json.dumps(rows, separators=(",", ":")).encode()
        result[root.name] = files
    return result


def projection(args):
    old, original, _, _, _, prior = combined.projection(args)
    raw = (args.integrated / "report.json").read_bytes()
    check(digest(raw) == combined.PIN and json.loads(raw)["inputs"] == prior, "wrong combined proof")
    raw = (args.integrated / "census.json").read_bytes()
    check(digest(raw) == combined.CENSUS["pin"] and json.loads(raw) == combined.census_inputs(args.bundle, args.dispatch),
          "wrong previous census")
    source, forward, _, _, inputs = loan_lengths.forward_projection(
        args.bundle / "ownership", args.dispatch, args.dispatch / "forward")
    r = (args.dispatch / "forward/report.json").read_bytes()
    check(digest(r) == loan_lengths.SEMANTIC["forward"]["pin"] and json.loads(r)["inputs"] == inputs, "wrong call replay")
    pool = old | original
    for name, text in (source | forward).items():
        check(pool.setdefault(name, text) == text, "conflicting proof " + name)
    new = {name: (machine.HERE / (name + ".lean")).read_text() for name in MODULES}
    used = machine.closure(pool | new, ENDPOINTS)
    check(not pool.keys() & new.keys() and new.keys() <= used.keys(), "wrong proof closure")
    before = {k: v for k, v in used.items() if k in pool}
    audit = scalar.verified.theorem_audit(sorted(new), TARGETS, ENDPOINTS)
    scan = walk()
    vm = {f: (machine.HERE / f).read_text() for f in VMS}
    for script in vm.values():
        check(set(scalar.imports(script)) <= new.keys(), "unexpected VM imports")
    info = dict(prior=[combined.PIN, combined.CENSUS["pin"], loan_lengths.SEMANTIC["forward"]["pin"]],
                imports=machine.digests(before), proof=machine.digests(new),
                scripts=machine.digests(dict(audit=audit, walk=scan, **vm)),
                production={name: {k: digest(v) for k, v in data.items()}
                            for name, data in production(args).items()}, packages=inventory(args))
    return before, new, audit, scan, vm, info


def run_vms(tree, vm, args, info):
    for name, source in vm.items():
        (tree / name).write_text(source)
    prelude = args.bundle / "mixed/Count/Prelude.lean"
    roots = folders(args)
    out = tree / "compare"
    out.mkdir()
    captures = production(args)
    for name, contents in captures.items():
        (out / name).mkdir()
        (out / name / "syntax.json").write_bytes(contents["syntax.json"])
    controls = machine.execute(tree, ["--run", VMS[0], str(prelude), str(out),
                                      *(str(roots[key]) for key in SAMPLES)])
    expected = [f"{roots[key].name} {n} receipts, {info['packages'][key]['functions']} declarations, "
                f"calls {'true' if roots[key].name == 'Forward' else 'false'}, {6*n} rejected row edits"
                for key, n in SAMPLES.items()]
    check(controls == expected, f"wrong controls {controls}")
    for name, contents in captures.items():
        actual = {p.name: p.read_bytes() for p in (out / name).iterdir()}
        check(actual == contents, "regenerated statements, definitions or matrices differ for " + name)
    print(*controls, sep="\n", flush=True)
    verdicts = machine.execute(tree, ["--run", VMS[1], str(prelude), *(str(p) for p in roots.values())])
    coverage = dict(zip(roots, verdicts, strict=True))
    for key, item in info["packages"].items():
        first = "none" if item["accepted"] else "put"
        check(coverage[key] == f"{item['route']} {str(item['accepted']).lower()} "
              f"{item['receipts']} {item['functions']} {first}", "wrong verdict for " + key)
    return controls, coverage


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    roots = ("bundle", "parent", "loans", "boxes", "agreement", "integrated", "dispatch")
    for name in roots:
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--checked", action="append", type=Path, default=[],
                        help="trust earlier objects after comparing regenerated parent sources")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive", type=Path)
    mode.add_argument("--work", type=Path)
    args = parser.parse_args()
    for name in roots:
        setattr(args, name, getattr(args, name).resolve())
    args.releases = args.integrated / "releases"
    before, new, audit, scan, vm, info = projection(args)
    print(len(before), "parent modules and", len(new), "new modules.", flush=True)
    if args.archive:
        check(not args.checked, "archive comparison has no Lean inputs")
        raw = (args.archive / "report.json").read_bytes()
        check(digest(raw) == PIN, "wrong aggregate report")
        data = json.loads(raw)
        check(data["inputs"] == info and set(data["replay"]) == set(new) and
              set(data["census"]) == set(info["packages"]), "changed inputs or coverage")
        print("Matched 34 accepted packages, 193 receipts and 3 exclusions. No Lean execution.")
        return
    tree = args.work.resolve()
    tree.mkdir()
    if args.checked:
        machine.load_dependencies(tree, [d.resolve() for d in args.checked], before)
        print("Trusting earlier objects with matching regenerated sources.", flush=True)
    else:
        machine.replay(tree, before, args.jobs)
    logs = machine.replay(tree, new, args.jobs)
    assumptions = machine.execute(tree, ["--stdin"], audit)
    dependencies = machine.execute(tree, ["--stdin"], scan)
    check(len(assumptions) == 1 and assumptions[0].startswith("Audited "), "missing assumption audit")
    check(len(dependencies) == 6 and all(s.startswith("Verified ") for s in dependencies),
          "wrong dependency checks")
    print(*assumptions, *dependencies, sep="\n", flush=True)
    controls, coverage = run_vms(tree, vm, args, info)
    check(projection(args)[-1] == info, "changed input while replaying")
    raw = scalar.canonical(dict(inputs=info, replay=logs, assumptions=assumptions,
                                dependencies=dependencies, controls=controls, census=coverage))
    (tree / "report.json").write_bytes(raw)
    print(digest(raw))
    check(digest(raw) == PIN, "different aggregate report")


if __name__ == "__main__":
    main()
