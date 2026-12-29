#!/usr/bin/env python3
"""Bind the two AddWithCarry bodies to a checked Lean calculation.

The native body_programs reader selects contiguous definitions and splits
lines at local identifiers. Lean interprets the lines, including both helper calls,
the conditional writes, scratch variables, jumps and tuple copies.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

if __package__:
    from . import hidden_dispatch, sail_correspondence, trajectory
    from .path_evidence import check, read_regular
else:
    import hidden_dispatch
    import sail_correspondence
    import trajectory
    from path_evidence import check, read_regular

HERE = Path(__file__).resolve().parent
PRELUDE = "933e3d7529bc6a9518b6b2b346174f488a0517a3fd2383da1595ee71353c5ba2"
PROCEDURES = ("zAddWithCarry", "zIsZero", "zinteger_subrange")


def specification(name):
    return read_regular(HERE/"body_programs"/name, 1 << 20, "bad instruction body specification")


def reader(mode, *inputs):
    return trajectory.run_checker("reconciliation/body_programs", [mode], inputs)


def sections(sail, snapshot, stubs_sha=None):
    decoder = read_regular(sail, 3 << 20, "bad Sail decoder")
    check(sha256(decoder).hexdigest() == sail_correspondence.isa_sail.SHA256,
          "different Sail decoder")
    base = read_regular(sail.with_name("v8_base.sail"), 2 << 20, "bad Sail base")
    prelude = read_regular(sail.with_name("prelude.sail"), 1 << 20, "bad Sail prelude")
    check(sha256(base).hexdigest() == sail_correspondence.BASE and
          sha256(prelude).hexdigest() == PRELUDE, "different Sail sources")
    kind = "carry" if stubs_sha is None else "register"
    extra = []
    if stubs_sha is not None:
        stubs = read_regular(sail.with_name("stubs.sail"), 1 << 20, "bad Sail stubs")
        check(sha256(stubs).hexdigest() == stubs_sha, "different Sail stubs")
        extra.append(stubs)
    return json.loads(reader(kind+"-parts", specification(kind+"-sections.json"),
                             base, prelude, hidden_dispatch.model(snapshot), *extra))


def extract(sail, snapshot):
    return sections(sail, snapshot)


def project(parts):
    return json.loads(reader("carry-project", trajectory.canonical(parts),
                             specification("carry-sections.json")))


def render(observed):
    return reader("carry-module", trajectory.canonical(observed)).decode()


def controls(parts):
    edits = specification("carry-edits.json")
    text = reader("carry-controls", trajectory.canonical(parts),
                  specification("carry-sections.json"), edits)
    return text.decode(), [row[0] for row in json.loads(edits)]


LOCAL = ("CarryBody", "CarryBodyProof", "CarryBodySail", "CarryBodyCells", "CarryBodyC",
         "CarryBodyChecked")
PRINTS = {"CarryBodyProof": "signed packing arithmetic",
          "CarryBodyChecked": "sourceBody generatedBody agrees same implements",
          "CarryBodySites": "aluEq sites handlerEq agreesHandler"}


def extension(observed, *, sites):
    names = LOCAL + (("CarryBodySites",) if sites else ())
    files = {name: read_regular(HERE/(name+".lean"), 1 << 20, "bad body module").decode()
             for name in names}
    files["CarryBodyObserved"] = render(observed)
    return files


def modules(sail, snapshot, *, sites=True):
    """Source-only extension for trajectory.with_handlers or standalone replay."""
    return extension(project(extract(sail, snapshot)), sites=sites)


def dependencies(sail, snapshot, bundle):
    if bundle is not None:
        raw = read_regular(bundle, trajectory.MAX_SOURCE, "bad trajectory source bundle")
        full = trajectory.with_handlers(trajectory.checked(raw))
        return trajectory.closure(full, "SailAddSites")
    tables = sail_correspondence.project(snapshot, sail)[0]
    files = {key: tables[key].decode() for key in ("SailFields", "SailBranchExcSys")}
    files.update({name: read_regular(HERE/(name+".lean"), 1 << 20, "bad ALU source").decode()
                  for name in ("RetailDecode", "SailControl", "SailAddition")})
    return files


def verify(reports, sites, names):
    expected = dict(PRINTS)
    if not sites:
        del expected["CarryBodySites"]
    if names:
        expected["CarryBodyControls"] = " ".join(names)
    for key, theorems in expected.items():
        reader("axioms", trajectory.canonical(["CarryBody", reports[key], theorems.split()]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sail", type=Path, required=True, help="path to instrs64.sail")
    parser.add_argument("--snapshot", type=Path, required=True, help="pinned armv9.c.gz")
    parser.add_argument("--lean-bin", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True, help="new output directory")
    parser.add_argument("--bundle", type=Path, help="also check the 181 sites from trajectory.json")
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--jobs", type=int, default=1, choices=(1, 2))
    args = parser.parse_args()
    lean = args.lean_bin.resolve(strict=True)
    out = args.out.resolve()
    version = subprocess.check_output([lean/"lean", "--version"], text=True).strip()
    check(version.startswith("Lean (version 4.30.0,"), "requires Lean 4.30.0")
    os.environ["LEAN_NUM_THREADS"] = "1"
    out.mkdir()
    parts = extract(args.sail, args.snapshot)
    observed = project(parts)
    sites = args.bundle is not None
    ext = extension(observed, sites=sites)
    names = []
    if args.controls:
        ext["CarryBodyControls"], names = controls(parts)
    deps = dependencies(args.sail, args.snapshot, args.bundle)
    check(not ext.keys() & deps.keys(), "overlapping body dependencies")
    files = deps | ext
    print(f"Checking {len(files)} modules in {out}.", flush=True)

    def progress(name, n, total):
        print(f"{n}/{total} rechecked {name}", flush=True)

    reports = trajectory.replay(files, out/"lean", lean, args.jobs,
                                       stack=131072, progress=progress)
    verify(reports, sites, names)
    for name, report in reports.items():
        (out/"lean"/(name+".log")).write_text(report)
    report = {
        "lean": version,
        "leanchecker": True,
        "model_sha256": hidden_dispatch.hidden.vector_sail.MODEL,
        "base_sha256": sail_correspondence.BASE,
        "prelude_sha256": PRELUDE,
        "sections_sha256": {key: sha256(value.encode()).hexdigest() for key, value in parts.items()},
        "files_sha256": sha256(trajectory.canonical(files)).hexdigest(),
        "modules": len(files),
        "sail_rows": len(observed["source"]),
        "c_rows": {key: {k: len(lines) for k, lines in observed[key].items()}
                   for key in PROCEDURES},
        "controls": names,
        "site_replay": sites,
    }
    (out/"report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Verified AddWithCarry, NZCV and {len(names)} controls.")
    if sites:
        print("Verified substitution at all 181 projected add/subtract sites.")


if __name__ == "__main__":
    main()
