"""Replay exact original Ukehi statements from a validated Windows release."""
import json
import os
import shutil
import subprocess
from zipfile import ZipFile

import data_package as package
import real_goals as real

cert = package.cert
machine = cert.machine


def produce(args, names):
    """Regenerate statements only from canonical Core, in a fresh disposable build."""
    work = args.work.resolve()
    work.mkdir()
    paths = []
    for name in names:
        path = work / (name + ".json")
        shutil.copyfile(args.inputs / path.name, path)
        paths.append(path)
    real.rust(work, paths, 2, True, statements=True)


def packet(args, name):
    path = args.work / (name + ".json")
    doc = json.loads(real.released_bytes(name, args), object_pairs_hook=real.unique)
    observed = real.read(path.with_suffix(".ukehi"))
    exact = real.read(path.with_suffix(".statements"))
    real.release(name, observed, doc)
    folder = args.provider if name in real.PROVIDER else args.reviewed
    with ZipFile(folder / (name + ".zip")) as archive:
        def load(key):
            member = name + ".evidence/" + key
            real.require(archive.namelist().count(member) == 1, "missing or ambiguous " + member)
            return archive.read(member)

        claims = [(g["id"], claim) for g, claim in zip(observed["goals"], exact["claims"], strict=True)]
        count = cert.identity.check(doc, dict(definitions=exact["definitions"], statements=claims), load)
        real.require(count == len(claims), "incomplete release inventory")
    return path.read_bytes(), observed, exact, doc


def bind(name, data, prelude):
    """Check all original statements, even those without a proof here."""
    core, observed, exact, doc = data
    real.release(name, observed, doc)
    real.require(observed["name"] == name and observed["core"] == cert.identity.tagged("core", core)
                 and observed["prelude"] == cert.identity.tagged("prelude", prelude.encode())
                 and observed["definitions"] == cert.identity.tagged("definitions", exact["definitions"].encode()),
                 f"{name}: mismatched release context")
    base = {k: observed[k] for k in ("rules", "prelude", "definitions")}
    rows = []
    for row, statement in zip(observed["goals"], exact["claims"], strict=True):
        domain = cert.static.rust.canonical(dict(base, statement=statement))
        real.require(cert.identity.tagged("goal", domain) == row["goal"],
                     "changed original " + row["id"])
        rows.append(dict(row, raw=statement))
    return rows


def controls(name, data, prelude, selected):
    core, observed, exact, doc = data
    cases = [
        (core + b"\n", observed, exact, doc),
        (core, {**observed, "rules": 1}, exact, doc),
        (core, observed, {**exact, "definitions": exact["definitions"] + "\n"}, doc),
        (core, observed, {**exact, "claims": exact["claims"][:-1]}, doc),
        (core, observed, exact, {**doc, "obligations": doc["obligations"][::-1]}),
        (core, observed, exact, {**doc, "assumptions": ["host"]}),
    ]
    for i, row in enumerate(observed["goals"]):
        if row["id"] in selected:
            claims = exact["claims"].copy()
            claims[i] = claims[i].rsplit("\n", 1)[0] + "\n  True"
            cases.append((core, observed, {**exact, "claims": claims}, doc))
    real.require(len(cases) == len(selected) + 6, "missing control")
    for case in cases:
        try:
            bind(name, case, prelude)
        except ValueError:
            continue
        raise ValueError("accepted changed " + name + " inputs")
    return len(cases)


def replay(tree, cache, modules, targets, roots, definitions, extra=()):
    """Compile the unmodified generated definitions, then check the proof modules."""
    tree.mkdir()
    prior = package.sources()
    deps = [dep for text in (*modules.values(), definitions)
            for dep in machine.scalar.imports(text) if dep not in modules and dep != "MakotoPkg.Defs"]
    parents = machine.closure(prior, [*deps, *extra])
    if "Makoto.V2" in parents:
        real.require(real.sha(parents["Makoto.V2"].encode()) ==
                     "c607d11c26659df95f7cbd72aae1b5bd068abb68c6ad996ea3d169d3ab27ce79",
                     "changed rules v2 library")
    machine.load_dependencies(tree, [cache.resolve()], parents)
    path = tree / "MakotoPkg/Defs.lean"
    path.parent.mkdir()
    path.write_text(definitions, encoding="utf-8", newline="\n")
    # Ukehi's generated recursive definitions can contain unused pattern variables.
    machine.execute(tree, ["-Dlinter.unusedVariables=false", "-o", "MakotoPkg/Defs.olean",
                           "MakotoPkg/Defs.lean"])
    subprocess.run(["leanchecker", "MakotoPkg.Defs"], cwd=tree, check=True,
                   env=dict(os.environ, LEAN_PATH=str(tree), LEAN_NUM_THREADS="1"))
    machine.replay(tree, modules, 2)
    # Defs can be empty. Check every proof and its transitive dependencies.
    audit = machine.scalar.verified.theorem_audit(list(modules), targets, roots)
    print(*machine.execute(tree, ["--stdin"], audit), sep="\n")
    real.require(path.read_bytes() == definitions.encode(), "changed definitions")


def files_inputs(args):
    doc = json.loads(real.released_bytes("files", args), object_pairs_hook=real.unique)
    with ZipFile(args.reviewed / "files.zip") as bundle:
        evidence = {}
        for row in doc["obligations"]:
            key = cert.identity.file_key(row["evidence"])
            member = "files.evidence/" + key
            real.require(bundle.namelist().count(member) == 1, f"missing or ambiguous {member}")
            evidence[key] = bundle.read(member)
    return (args.inputs / "files.json").read_bytes(), real.read(args.inputs / "files.ukehi"), doc, evidence


def files_controls(bind, modules, files, original):
    core, rows, doc, evidence = files
    first = next(iter(evidence))
    changes = [
        (modules, core + b"\n", rows, doc, evidence),
        (modules, core, {**rows, "rules": 1}, doc, evidence),
        (modules, core, {**rows, "goals": rows["goals"][::-1]}, doc, evidence),
        (modules, core, rows, {**doc, "assumptions": ["extra"]}, evidence),
        (modules, core, rows, {**doc, "base": rows["core"]}, evidence),
        (modules, core, rows, {**doc, "obligations": doc["obligations"][:-1]}, evidence),
        (modules, core, rows, doc, {**evidence, first: evidence[first] + b" "}),
        ({**modules, "Makoto.V2": modules["Makoto.V2"] + "\n"}, *files),
        ({**modules, "Makoto.Prelude": modules["Makoto.Prelude"] + "\n"}, *files),
    ]
    text = modules["FilesReleased"]
    for _, typ in original:
        marker = typ + " := by\n"
        real.require(text.count(marker) == 1, "ambiguous FILES statement")
        other = text.replace(marker, typ + " ∧ False := by\n")
        changes.append(({**modules, "FilesReleased": other}, *files))
    for case in changes:
        try:
            bind(*case)
        except ValueError:
            continue
        raise ValueError("accepted changed FILES inputs")
    return len(changes)
