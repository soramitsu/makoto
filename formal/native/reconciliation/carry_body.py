#!/usr/bin/env python3
"""Bind the two AddWithCarry bodies to a checked Lean calculation.

This reader selects contiguous definitions and splits lines at local
identifiers. Lean interprets the lines, including both helper calls,
the conditional writes, scratch variables, jumps and tuple copies.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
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
TUPLE = "ztuple_z8z5bvzCz0z5bv4z9"
PROTOTYPES = {
    "zAddWithCarry": f"void zAddWithCarry(struct {TUPLE} *rop, lbits, lbits, uint64_t);",
    "zIsZero": "bool zIsZero(lbits);",
    "zinteger_subrange": "void zinteger_subrange(lbits *rop, sail_int, sail_int, sail_int);",
}

C_NAMES = re.compile(r"\b(?:z(?:ghz|gaz|gsz|cbz)\d+|zx|zy|zcarry_in|zn|zzz|zc|zv|zi|zhi|zlo|"
                     r"(?:case|finish_match|end_block_exception|end_function|cleanup|end_cleanup)_\d+)\b|"
                     r"\bUINT64_C\(0b[01]\)|\bINT64_C\([01]\)")
S_NAMES = re.compile(r"\b(?:unsigned_sum|signed_sum|result|carry_in|x|y|i|hi|lo|n|z|c|v|UInt|SInt|0b[01])\b")


def rows(text, names):
    lines = []
    for raw in text.splitlines():
        line = raw.strip()
        if line:
            fields = list(filter(None, re.split("(" + names.pattern + ")", line)))
            check("".join(fields) == line, "changed lexical projection")
            lines.append(fields)
    return lines


def unique(data, key):
    first = data.find(key)
    check(first >= 0 and data.find(key, first + len(key)) == -1, f"ambiguous {key!r}")
    return first


def section(data, first, last):
    """The terminator of each selected function is at column zero."""
    start = unique(data, first)
    end = unique(data, last)
    check(start <= end, "reversed function boundaries")
    return data[start:data.index(b"\n}", end) + 2].decode("ascii")


def procedure(text, name):
    head = PROTOTYPES[name]
    start = f"\nvoid startup_{name}(void)\n{{\n"
    finish = f"\nvoid finish_{name}(void)\n{{\n"
    check(text.startswith(head + "\n") and text.endswith("\n}"), "bad C boundaries")
    before, runtime = text[len(head):-2].split(start)
    inner, after = runtime.split(finish)
    startup, body = inner.split("\n}", 1)
    check(body.strip().endswith("\n}"), "truncated C body")
    labels = re.findall(r"^\s*([a-z_]+_\d+): ;$", body, re.M)
    declared = re.findall(r"^\s*__label__ (.*);$", body, re.M)
    labels_in_scope = [x for group in declared for x in group.split(", ")]
    check(len(set(labels)) == len(labels) and sorted(labels) == sorted(labels_in_scope),
          "duplicate or unbound label")
    for branch in re.finditer(r"^\s*goto (\w+);$", body, re.M):
        check(branch[1] in labels and body.index(branch[1] + ": ;") > branch.start(),
              "backward or unresolved generated branch")
    return {key: rows(value, C_NAMES) for key, value in (
        ("globals", before), ("startup", startup), ("body", body), ("finish", after))}


def extract(sail, snapshot):
    decoder = read_regular(sail, 3 << 20, "bad Sail decoder")
    check(sha256(decoder).hexdigest() == sail_correspondence.isa_sail.SHA256,
          "different Sail decoder")
    base = read_regular(sail.with_name("v8_base.sail"), 2 << 20, "bad Sail base")
    prelude = read_regular(sail.with_name("prelude.sail"), 1 << 20, "bad Sail prelude")
    check(sha256(base).hexdigest() == sail_correspondence.BASE and
          sha256(prelude).hexdigest() == PRELUDE, "different Sail sources")
    source = section(base, b"val AddWithCarry :", b"function AddWithCarry (")
    helpers = []
    for name in ("IsZero", "integer_subrange"):
        start = unique(prelude, f"\nfunction {name}(".encode()) + 1
        helpers.append(prelude[start:prelude.index(b"\n", start)].decode("ascii"))
    model = hidden_dispatch.model(snapshot)
    start = unique(model, f"\nstruct {TUPLE} {{".encode()) + 1
    end = unique(model, f"\nstatic bool EQUAL({TUPLE})".encode())
    layout = model[start:end].decode("ascii")
    bodies = {name: section(model, decl.encode(), f"\nvoid finish_{name}(void)".encode())
              for name, decl in PROTOTYPES.items()}
    return {"source": source, "helpers": "\n".join(helpers), "layout": layout, **bodies}


def project(parts):
    procedures = {name: procedure(parts[name], name) for name in PROTOTYPES}
    scratch = [r[1] for p in procedures.values() for r in p["globals"]]
    check(len(scratch) == len(set(scratch)), "aliased generated scratch cells")
    return {"source": rows(parts["source"], S_NAMES), "helpers": rows(parts["helpers"], S_NAMES),
            "layout": rows(parts["layout"], C_NAMES), **procedures}


def literal(lines):
    return "[\n    " + ",\n    ".join(json.dumps(line) for line in lines) + "]"


def render(observed):
    text = ["import CarryBodyC", "namespace NiuePay.CarryBody.Observed"]
    for key in ("source", "helpers", "layout"):
        text.append(f"def {key} : Rows := " + literal(observed[key]))
    for key in PROTOTYPES:
        text.append(f"def {key} : C.Proc where")
        for field, lines in observed[key].items():
            text.append(f"  {field} := " + literal(lines))
    return "\n".join(text + ["end NiuePay.CarryBody.Observed", ""])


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
        for name in theorems.split():
            label = "'NiuePay.CarryBody." + name + "' "
            got = [line for line in reports[key].splitlines() if line.startswith(label)]
            check(len(got) == 1, f"missing report for {name}")
            if got[0] == label + "does not depend on any axioms":
                continue
            match = re.fullmatch(re.escape(label) + r"depends on axioms: \[([^]]+)\]", got[0])
            check(match and set(match[1].split(", ")) <= {"propext", "Quot.sound", "Classical.choice"},
                  f"unexpected axioms for {name}")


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
        if __package__:
            from . import carry_body_controls
        else:
            import carry_body_controls
        ext["CarryBodyControls"], names = carry_body_controls.render(parts, observed)
    deps = dependencies(args.sail, args.snapshot, args.bundle)
    check(not ext.keys() & deps.keys(), "overlapping body dependencies")
    files = deps | ext
    print(f"Checking {len(files)} modules in {out}.", flush=True)

    def progress(name, n, total):
        print(f"{n}/{total} rechecked {name}", flush=True)

    reports = trajectory.kernel.replay(files, out/"lean", lean, args.jobs,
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
        "files_sha256": sha256(trajectory.kernel.canonical(files)).hexdigest(),
        "modules": len(files),
        "sail_rows": len(observed["source"]),
        "c_rows": {key: {k: len(lines) for k, lines in observed[key].items()}
                   for key in PROTOTYPES},
        "controls": names,
        "site_replay": sites,
    }
    (out/"report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Verified AddWithCarry, NZCV and {len(names)} controls.")
    if sites:
        print("Verified substitution at all 181 projected add/subtract sites.")


if __name__ == "__main__":
    main()
