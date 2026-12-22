"""Lift the grouped counter proof to all reachable frames and legal schedules."""
import argparse
import json
from pathlib import Path

import loan_canonical as family

cold, machine, flow = family.flow.cold, family.machine, family.flow
digest, check = family.digest, family.check
MODULE = "LoanCanonicalFrames"
PIN = "2674e6a0611df6a1a6e69be09ca3fbc605bb9e86cc673be718331f4ed780839d"


def projection(bundle, root):
    folder = root / "canonical"
    raw = (folder / "report.json").read_bytes()
    check(digest(raw) == family.PIN, "changed grouped counter report")
    before, checked, _, _, _, previous = family.projection(bundle, root, folder)
    check(json.loads(raw)["inputs"] == previous, "changed counter proof inputs")
    shared = before | checked
    spec = cold.projection(bundle, root)
    raw = (root / "cold/report.json").read_bytes()
    check(digest(raw) == cold.PIN, "changed cold proof report")
    saved = json.loads(raw)
    check(cold.encode(spec, saved["inputs"], saved["reports"]) == raw, "wrong cold sources")
    for name, source in spec[0].items():
        check(shared.setdefault(name, source) == source, "inconsistent module " + name)
    parents = machine.closure(shared, ["LoanCanonicalControls", "LoanFrameTyped"])
    new = {MODULE: (family.HERE / (MODULE + ".lean")).read_text()}
    check(MODULE not in shared and machine.closure(parents | new, [MODULE]) == parents | new,
          "different frame corollary closure")
    targets = ["interval", "scope", "strengthen", "family", "every", "released"]
    audit = machine.scalar.verified.theorem_audit(
        [MODULE], [family.NS + ".Frames." + t for t in targets], [MODULE])
    return parents, new, audit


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
    parents, new, audit = projection(args.bundle.resolve(), args.dispatch.resolve())
    info = dict(cold=cold.PIN, canonical=family.PIN, imports=machine.digests(parents),
                proof=machine.digests(new), audit=digest(audit.encode()))
    print(len(parents), "parents and one frame corollary.", flush=True)
    if args.archive:
        raw = (args.archive / "report.json").read_bytes()
        check(digest(raw) == PIN and json.loads(raw)["inputs"] == info, "wrong frame corollary")
        print("Matched the family and release corollaries. No Lean execution.")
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
    raw = flow.canonical(dict(inputs=info, reports=logs, assumptions=assumptions))
    (tree / "report.json").write_bytes(raw)
    print(*assumptions, digest(raw))


if __name__ == "__main__":
    main()
