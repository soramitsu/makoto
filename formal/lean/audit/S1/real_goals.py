"""Compare DataGoalGen with production Ukehi on the acceptance and Windows binaries.

This is a differential check, not a validity proof or a certificate verifier.
Both observers run on the same canonical Core bytes. A function contributes
only if Lean produces its complete list. With --declarations, every example,
lemma and specification function must also produce its complete list.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from zipfile import ZipFile

import data_goal


HERE, ROOT = data_goal.HERE, data_goal.ROOT
sys.path.insert(0, str(ROOT / "formal/native"))
try:
    from core_binding import encoded, run_checker
finally:
    sys.path.pop(0)
ACCEPTANCE = ("mask", "divrem", "search", "transfer", "codec", "fill", "ledger")
WINDOWS = (*ACCEPTANCE, "octet", "pair", "workspace")
PROVIDER = ("crypto", "tls")
SERVICES = ("gate", "files", "echo", *PROVIDER)
LIBRARIES = ("sha2", "norito")
SUITES = {"acceptance": ACCEPTANCE, "windows": WINDOWS, "windows-reader": (*WINDOWS, "escape"),
          "windows-services": SERVICES, "windows-release": (*WINDOWS, *SERVICES),
          "libraries": LIBRARIES, "archive": (*ACCEPTANCE, *LIBRARIES)}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    fields = dict(pairs)
    require(len(fields) == len(pairs), "duplicate JSON field")
    return fields


def read(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def library_pins(directory):
    """Check all three linked source trees, including the release patch to SHA-2."""
    root = ROOT / "libraries"
    helpers = runpy.run_path(str(root / "checkout.py"))
    pins = helpers["load_export_sources"](root)
    patches = helpers["release_patches"](root, pins)
    names = (*LIBRARIES, "simdutf8")
    expected = {name: patches.get(name, pins[name])["sha256"] for name in names}
    require(helpers["exported_digests"](directory, names) == expected, "wrong Norito release closure")
    return expected


def service_sources(folder):
    """Prepare the exact fixtures used for Windows service and provider releases."""
    scripts = ROOT / "scripts"
    original = sys.path.copy()
    try:
        sys.path.insert(0, str(scripts))
        setup = runpy.run_path(str(scripts / "check-windows-services.py"))
        setup["prepare"](folder)
    finally:
        sys.path[:] = original
    # Path.write_text in the Windows recipe writes CRLF just for this
    # generated body. Its byte offsets are part of the canonical Core.
    body = folder / "files/src/main.mkt"
    body.write_text(body.read_text(encoding="utf-8"), encoding="utf-8", newline="\r\n")
    for name in PROVIDER:
        shutil.copytree(scripts / "windows-crypto" / name, folder / name,
                        ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))


def core(name, args):
    if args.cores:
        return (args.cores / (name + ".json")).read_bytes()
    if name in LIBRARIES:
        base = args.libraries.resolve()
    elif name in SERVICES:
        base = args.work.resolve() / "services"
    else:
        base = ROOT / "examples" if name in ACCEPTANCE else ROOT / "formal/native/windows/fixtures"
    package = base / name
    return subprocess.check_output([args.makotoc.resolve(), "emit-core", package], cwd=package,
                                   env=dict(os.environ, KAMOTSU_EVIDENCE_CACHE="off", PATH=""),
                                   stdin=subprocess.DEVNULL).removesuffix(b"\n")


def fragment(file, start, stop):
    text = (HERE / file).read_text(encoding="utf-8")
    require(text.count(start) == text.count(stop) == 1, f"changed printer boundaries in {file}")
    return text[text.index(start):text.index(stop, text.index(start))]


def rust(work, paths, jobs, declarations, *, statements=False):
    tree = work / "source"
    data_goal.prepare(tree)
    examples = tree / "crates/ukehi/examples"
    shutil.copyfile(HERE / "real_goals.rs", examples / "real_goals.rs")
    printer = fragment("data_goal.rs", "fn carrier(", "fn check(")
    (examples / "real_goals_printer.inc").write_text(printer, encoding="utf-8")
    flags = ["--declarations"] if declarations else []
    if statements:
        flags.append("--statements")
    flags.extend(p for p in paths if p.stem not in SERVICES)
    if any(p.stem in SERVICES for p in paths):
        flags.append("--rules-2")
        flags.extend(p for p in paths if p.stem in SERVICES)
    subprocess.run(["cargo", "run", "-q", "--locked", "--offline", "-j", str(jobs),
                    "-p", "ukehi", "--example", "real_goals", "--", *flags],
                   cwd=tree, env=dict(os.environ, CARGO_TARGET_DIR=str(tree / "target")), check=True)
    inputs = [examples / name for name in ("real_goals.rs", "real_goals_printer.inc")]
    inputs.extend([tree / "Cargo.toml", tree / "Cargo.lock", tree / data_goal.PRELUDE, tree / data_goal.LISTS])
    for crate in ("ukehi", "makoto-base", "makoto-core", "makoto-validate", "makoto-interp"):
        directory = tree / "crates" / crate
        inputs.append(directory / "Cargo.toml")
        inputs.extend((directory / "src").rglob("*.rs"))
    return {path.relative_to(tree).as_posix(): sha(path.read_bytes()) for path in inputs}


def lean(work, paths, jobs, cache, declarations):
    tree = work / "lean"
    tree.mkdir()
    version = (ROOT / "formal/lean/lean-toolchain").read_text().strip().removeprefix("leanprover/lean4:v")
    require(subprocess.check_output(["lean", "--version"], text=True).startswith(f"Lean (version {version},"),
            f"expected Lean {version}")
    # Expose the existing private formatter without changing the VM.
    printer = ("import DataGoalGen\nopen Makoto.S1 Schema Raw Full Goal\n" +
               fragment("DataGoalVM.lean", "private def spelled ", "private def functions ") +
               "\ndef realGoalRows := shown\n"
               "def realExampleTerm (p : Program) (t : Term) := term p [] 100000 [] t\n")
    driver = (HERE / "RealGoals.lean").read_text(encoding="utf-8")
    modules = {"RealGoalsPrinter": printer, "RealGoals": driver}
    laws = {name: (HERE / (name + ".lean")).read_text(encoding="utf-8")
            for name in ("DataLemmaLaw", "DataLemmaSum", "DataLemmaDigitsMath", "DataLemmaDigitsCore",
                         "DataLemmaDigits", "DataLawRoutes", "DataWorkspaceModel", "DataExampleGoals",
                         "DataLemmaQuestions", "DataSpecQuestions", "DataExampleTranscript")}
    sources = data_goal.machine.closure({**data_goal.parents(), **data_goal.sources(), **laws, **modules}, ["RealGoals"])
    if not cache:
        data_goal.machine.replay(tree, sources, jobs)
    else:
        # Quick development runs may reuse explicitly trusted olean directories.
        # Require the source next to each selected object, even for overlays.
        for name, text in sources.items():
            if name in modules:
                (tree / (name + ".lean")).write_text(text, encoding="utf-8")
                continue
            rel = Path(*name.split(".")).with_suffix(".olean")
            obj = next((path / rel for path in cache if (path / rel).is_file()), None)
            require(obj and obj.with_suffix(".lean").read_text(encoding="utf-8") == text,
                    f"missing or stale cached module {name}")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [tree, *cache])), LEAN_NUM_THREADS="1")
    flags = ["-j1", "-s131072", "-M6800", "-DwarningAsError=true"]
    if cache:
        subprocess.run(["lean", *flags, "-o", "RealGoalsPrinter.olean", "RealGoalsPrinter.lean"],
                       cwd=tree, env=env, check=True)
    extra = ["--declarations"] if declarations else []
    subprocess.run(["lean", *flags, "--run", "RealGoals.lean", *extra, *paths], cwd=tree, env=env, check=True)
    return {name: sha(text.encode()) for name, text in sorted(sources.items())}


def released_bytes(name, args):
    if args.reviewed:
        folder = args.provider if name in PROVIDER else args.reviewed
        with ZipFile(folder / (name + ".zip")) as archive:
            require(archive.namelist().count(name + ".ofuda") == 1, f"{name}: ambiguous or absent Ofuda")
            return archive.read(name + ".ofuda")
    directory = args.reader_inputs if name == "escape" else args.windows_inputs
    return (directory / (name + ".ofuda")).read_bytes()


def release(name, expected, doc):
    """Bind every ordered obligation and the Windows release identity."""
    require(run_checker("s1_goals", ["--release", name], [encoded(expected), encoded(doc)]) == b"ok",
            f"{name}: inconsistent release identity")


def compare(name, raw, expected, actual, declarations=False):
    """Pass the exact Core bytes and both independent observer transcripts."""
    mode = "--declarations" if declarations else "--compare"
    report = run_checker("s1_goals", [mode, name], [raw, encoded(expected), encoded(actual)])
    return json.loads(report, object_pairs_hook=unique)


def print_controls(work, transfer):
    """Mutate the real transfer report outside the production validator."""
    program = encoded(read(transfer))
    paths = []
    for change in ("no-io", "not-literal", "wrong-slot"):
        path = work / (change + ".json")
        path.write_bytes(run_checker("s1_goals", ["--print-control", change], [program]))
        paths.append(path)
    return paths


def check_controls(paths, packages):
    for path in paths:
        observation = Path(str(path) + ".lean-observation").read_bytes()
        require(run_checker("s1_goals", ["--check-control"],
                            [encoded(packages["transfer"]), observation]) == b"ok",
                f"accepted changed console call {path.stem}")
    return [path.stem for path in paths]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="new folder for transcripts and report")
    parser.add_argument("--suite", choices=SUITES, default="windows")
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--cores", type=Path, help="canonical <package>.json Core files")
    inputs.add_argument("--makotoc", type=Path, help="compiler for fresh verified Core emission")
    parser.add_argument("--libraries", type=Path, help="pinned checkout.py --export-release norito directory")
    parser.add_argument("--windows-inputs", type=Path, help="also compare ordered Windows Ofuda identities")
    parser.add_argument("--reader-inputs", type=Path, help="separate escape Ofuda for windows-reader")
    parser.add_argument("--reviewed", type=Path, help="directory of reviewed Windows release zips for one target")
    parser.add_argument("--provider", type=Path, help="directory of Windows provider zips for the same target")
    parser.add_argument("--lean-cache", type=Path, action="append", default=[], help="trusted olean tree, overlay first")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--require-all", action="store_true", help="fail if any body was refused by goals")
    parser.add_argument("--declarations", action="store_true",
                        help="also require every specification, lemma and example transcript to match")
    parser.add_argument("--print-controls", action="store_true", help="require accepted transfer and three refusals")
    args = parser.parse_args()
    if bool(args.reader_inputs) != bool(args.windows_inputs and args.suite == "windows-reader"):
        parser.error("provide --reader-inputs exactly for --suite windows-reader with --windows-inputs")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    libraries = args.suite in ("libraries", "archive")
    if bool(args.libraries) != bool(libraries and args.makotoc):
        parser.error("use --libraries only and always for fresh emission of the library suites")
    services = args.suite in ("windows-services", "windows-release")
    if bool(args.reviewed) != bool(args.provider) or (args.reviewed and not services):
        parser.error("use --reviewed and --provider together for windows-services or windows-release")
    if args.windows_inputs and (libraries or services):
        parser.error("--windows-inputs requires a console suite")
    if args.print_controls and "transfer" not in SUITES[args.suite]:
        parser.error("--print-controls requires transfer")
    pins = library_pins(args.libraries.resolve()) if args.libraries else None
    work = args.work.resolve()
    work.mkdir()
    files = work / "inputs"
    files.mkdir()
    paths = {name: files / (name + ".json") for name in SUITES[args.suite]}
    if services and args.makotoc:
        service_sources(work / "services")
    for name, path in paths.items():
        path.write_bytes(core(name, args))
    if args.libraries:
        require(library_pins(args.libraries.resolve()) == pins, "library sources changed during emission")
    rust_sources = rust(work, list(paths.values()), args.jobs, args.declarations)
    changed = print_controls(work, paths["transfer"]) if args.print_controls else []
    sources = lean(work, [*paths.values(), *changed], args.jobs, [p.resolve() for p in args.lean_cache],
                   args.declarations)
    packages, producer = {}, None
    for name, path in paths.items():
        expected = read(path.with_suffix(".ukehi"))
        actual = read(Path(str(path) + ".lean-observation"))
        row = packages[name] = compare(name, path.read_bytes(), expected, actual, args.declarations)
        if args.windows_inputs or args.reviewed:
            ofuda = released_bytes(name, args)
            doc = json.loads(ofuda, object_pairs_hook=unique)
            release(name, expected, doc)
            identity = dict(target=doc["codegen"]["target"], build=doc["toolchain"]["build"])
            require(producer is None or producer == identity, "mixed Windows targets or compiler builds")
            producer = identity
            row["ofuda_sha256"] = sha(ofuda)
        print(f"{name}: {row['equal']}/{row['bodies']} equal, {row['compared']}/{row['total']} goals, "
              f"{row['recognized']}/{row['additional']} lemma laws recognized, "
              f"static {row['accepted']}, layered {row['layered']}, spec model {row['modeled']}, "
              f"entry {row['entry_run']}, refused {row['refused']}")
    controls = check_controls(changed, packages)
    totals = {key: sum(row[key] for row in packages.values())
              for key in ("bodies", "equal", "matched", "compared", "total", "additional", "recognized")}
    report = dict(suite=args.suite, declarations=args.declarations, packages=packages,
                  reused_oleans=bool(args.lean_cache), lean=sources,
                  rust=rust_sources, libraries=pins, producer=producer, totals=totals, controls=controls)
    (work / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print(f"Compared {totals['equal']}/{totals['bodies']} bodies, {totals['compared']}/{totals['total']} goals. "
          f"{totals['recognized']}/{totals['additional']} additional lemma laws recognized. "
          f"{len(controls)} print mutations rejected. "
          "Goal validity is not checked by this comparison.")
    if args.require_all and any(row["refused"] for row in packages.values()):
        parser.error("at least one function was refused")


if __name__ == "__main__":
    main()
