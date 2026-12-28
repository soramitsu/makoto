"""Compare all String and HashMap obligations across three native coverage reports.

Supply all three reports with their producing kamotsu executable to check
native coverage, then compare classes and full propositions by ID across
the source packages. Use --prove-all under lake env to recheck every
original obligation in each package with its own declarations.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
from linked_goals import (
    compare_coverage, family_proofs, fill_theorems, lean_environment, native_tool, observer, prove_module, read_inventory,
)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
STORE = HERE / "linked_text/store.json"
PINS = json.loads(STORE.read_bytes())
STORE_DEFS, MAP = PINS["DEFS"], PINS["MAP"]
LOOKUP, RETURNS, WRITES = PINS["LOOKUP"], PINS["RETURNS"], PINS["WRITES"]
UPDATE_LAWS, COLLECTION_EXAMPLES = PINS["UPDATE_LAWS"], PINS["COLLECTION_EXAMPLES"]
TEXT_DEFS = "6a8a6472b4aced5b337fd9d1390c259a4212e0111d8f05bb20c7b87153346294"
COLLECTION_DEFS = "6f8c7906e45cb955a1466817c30a760d183ad7833b97d5a2b08e5d6fbd96ade0"
COLLECTION_INVENTORY = "e64ea8c4c7d462a02227d34aa7bb8413313922a3b052ac12c448693bd5c3809f"
# StoreTable and StoreChains supply auxiliary lemmas. The other templates
# carry all 196 collection obligations also proved in kvstore_decrease.
OPERATION_PARTS = (
    "Table", "Lookup", "Chains", "Examples", "Writes", "Returns", "Laws",
    "MapView", "MapGet", "MapInsert", "MapDelete",
)
LEMMA_PARTS = (
    "ValidityLemmas", "LookupLemmas", "PushLemmas", "ReplaceLemmas", "EraseLemmas",
    "PrefixLemmas", "TableSearch", "TableEqual", "TablePush", "TableReplace", "TableErase",
)
HELPER_PARTS = ("Definitions", "Search", "Append", "Replace")


def store_checks(directory, mode, templates=HERE):
    result = subprocess.run([native_tool("linked_text"), "kvstore", mode, directory,
                             ROOT / "formal/lean/Makoto/Prelude.lean", templates, STORE], capture_output=True)
    if 2 <= result.returncode <= 18 and not result.stdout:
        raise ValueError(result.stderr.decode("utf-8").strip())
    result.check_returncode()
    return result.stdout


def text_checks(directory, package, templates=HERE):
    result = subprocess.run([native_tool("linked_text"), package, "checks", directory,
                             ROOT / "formal/lean/Makoto/Prelude.lean", templates,
                             directory.parent / "makoto_text"], capture_output=True)
    if 2 <= result.returncode <= 11 and not result.stdout:
        raise ValueError(result.stderr.decode("utf-8").strip())
    result.check_returncode()
    return result.stdout.decode("utf-8")


def prove_text(work, module, package, declarations, env):
    checks = text_checks(work / package, package)
    prove_module(work, module, declarations, checks, env)
    print(f"{module} checked 206 string obligations, plus boundary cases.", flush=True)


def inventory(directory, package, report, expected, kamotsu=None, controls=False):
    if package == "makoto_collections":
        if hashlib.sha256((directory / "inventory.tsv").read_bytes()).hexdigest() != COLLECTION_INVENTORY:
            raise ValueError("review the changed makoto_collections inventory")
    if report is not None:
        compare_coverage(directory, report, package, kamotsu=kamotsu, controls=controls)
    return read_inventory(directory, package, expected)


def compare(library, linked, prefixes):
    selected = {name: value for name, value in linked.items() if name.startswith(prefixes)}
    if selected.keys() != library.keys():
        raise ValueError(f"changed library IDs: {sorted(library.keys() ^ selected.keys())}")
    for name, value in library.items():
        if selected[name] != value:
            raise ValueError(f"changed class or statement for {name}")


def collection_selection(directory, package, goals, kind):
    prior = "\n".join(name for name in (*LOOKUP, *WRITES) if "#d.lemma." in name)
    run = subprocess.run([native_tool("collection_audit"), kind, directory / "inventory.tsv", package, prior],
                         capture_output=True)
    if run.returncode == 1 and run.stderr == b"invalid collection inventory or range template\n":
        raise ValueError(f"review the changed {package} {kind} inventory")
    run.check_returncode()
    return {name: goals[name] for name in run.stdout.decode("utf-8").splitlines()}


def helper_goals(directory, package, goals):
    return collection_selection(directory, package, goals, "helper")


def lemma_goals(directory, package, goals):
    return collection_selection(directory, package, goals, "lemma")


def lemma_proofs(goals, templates=HERE):
    # Validate the theorem slot and its run_cmd once, with the same
    # independent template checks as the other linked proof families.
    template = fill_theorems(templates / "CollectionTableRange.lean.inc", {"bounds": "@bounds@"})
    with tempfile.TemporaryDirectory(prefix="collection-lemmas-") as tmp:
        source, records = Path(tmp) / "range", Path(tmp) / "records"
        source.write_text(template, encoding="utf-8")
        with records.open("wb") as stream:
            for name, (kind, statement) in goals.items():
                if any(c in name + kind for c in "\t\n\0") or "\0" in statement:
                    raise ValueError("invalid collection record separator")
                stream.write(f"{name}\t{kind}\t{statement}\0".encode("utf-8"))
        result = subprocess.check_output([native_tool("collection_audit"), "render", records, source])
    names, ranges = result.decode("utf-8").split("\0")
    explicit = {name: goals[name] for name in names.splitlines()}
    return ranges + family_proofs(explicit, templates, "Collection", LEMMA_PARTS)


def collection_operations(goals, strings, helpers, lemmas, templates=HERE):
    """Every standalone ID must be consumed once, using its own full proposition."""
    pending = dict(goals)
    for group in (strings, helpers, lemmas):
        for name, goal in group.items():
            if pending.pop(name, None) != goal:
                raise ValueError(f"unknown, changed or repeated makoto_collections obligation {name}")
    # family_proofs rejects missing, unknown and duplicate theorem slots.
    return family_proofs(pending, templates, "Store", OPERATION_PARTS)


def prove(work, packages, args):
    env = lean_environment(work)
    if args.prove_all:
        cmd = ["bash", HERE / "kvstore_decrease.sh"]
        if args.release:
            cmd.append("--release")
        if args.kvstore:
            cmd.extend(["--coverage", args.kvstore, "--kamotsu", args.kamotsu])
        if args.traces:
            cmd.extend(["--traces", work / "traces.json"])
        subprocess.run(cmd, check=True)
        for package, module in (("makoto_text", "Text"), ("kvstore", "StoreText")):
            prove_text(work, module, package, packages[package][0], env)
    for package, prefix in (("makoto_collections", ""), ("kvstore", "Store")):
        definitions, goals = packages[package]
        if args.prove_all or args.prove_helpers:
            helpers = helper_goals(work / package, package, goals)
            checks = family_proofs(helpers, HERE, "Collection", HELPER_PARTS)
            prove_module(work, prefix + "Helpers", definitions, checks, env)
            print(f"Checked {len(helpers)} original collection helper obligations in {package}.", flush=True)
        if args.prove_all or args.prove_lemmas:
            lemmas = lemma_goals(work / package, package, goals)
            prove_module(work, prefix + "Lemmas", definitions, lemma_proofs(lemmas), env)
            print(f"Checked {len(lemmas)} original collection lemma obligations in {package}.", flush=True)
        if args.prove_all and package == "makoto_collections":
            strings = {k: v for k, v in goals.items() if k.startswith("string::")}
            checks = collection_operations(goals, strings, helpers, lemmas)
            prove_module(work, "CollectionOperations", definitions, checks, env)
            prove_text(work, "CollectionText", package, definitions, env)
            print(f"Lean and leanchecker checked all {len(goals)} original {package} obligation IDs.", flush=True)


def remaining(directory, text, helpers, lemmas):
    """Complement of the Lean drivers' selected IDs, in native report order.

    This is a scope comparison. Running the drivers is necessary to check proofs.
    """
    selected = json.loads(store_checks(directory, "store-inventory"))
    # Ten returns have individual pins and also belong to the full HashMap
    # inventory. Check the two identities without counting a return twice.
    for group in (LOOKUP, RETURNS, WRITES, UPDATE_LAWS, COLLECTION_EXAMPLES):
        for name, digest in group.items():
            if name.startswith(MAP + "::"):
                if selected.get(name) != digest:
                    raise ValueError(f"mismatched HashMap return {name}")
            elif name in selected:
                raise ValueError(f"repeated selection {name}")
            else:
                selected[name] = digest

    # Linked and standalone string digests differ. compare() has matched
    # the classes and raw statements, and read_inventory checked both hashes.
    other = set()
    for group in (text, helpers, lemmas):
        overlap = group.keys() & (selected.keys() | other)
        if overlap:
            raise ValueError(f"overlapping proof selection for {min(overlap)}")
        other.update(group)
    rows = (directory / "inventory.tsv").read_bytes().splitlines(keepends=True)
    outside, digests = [], set()
    for row in rows:
        name, _, digest = row.decode().rstrip("\n").split("\t")
        if name in selected:
            if digest != "sha256:" + selected.pop(name):
                raise ValueError(f"changed selected goal {name}")
        elif name in other:
            other.remove(name)
        else:
            outside.append(row)
            continue
        digests.add(digest)
    if selected or other:
        raise ValueError(f"missing selected goal {min(selected.keys() | other)}")
    return b"".join(outside), len(rows) - len(outside), len(digests)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("text", "collections", "kvstore"):
        parser.add_argument(f"--{name}", type=Path, metavar="REPORT",
                            help=f"native proof-coverage JSON for {name}")
    parser.add_argument("--kamotsu", type=Path, metavar="PATH",
                        help="producer of all three native reports, required with reports")
    parser.add_argument("--report-controls", action="store_true",
                        help="exercise rejection of changed coverage reports")
    parser.add_argument("--release", action="store_true", help="use release-mode Rust libraries")
    parser.add_argument("--prove-helpers", action="store_true",
                        help="also run Lean and leanchecker on the collection helpers in both packages")
    parser.add_argument("--prove-lemmas", action="store_true",
                        help="check the 997 collection lemma obligations in both packages")
    parser.add_argument("--prove-all", action="store_true",
                        help="require complete Lean coverage of text, collections and the linked store")
    parser.add_argument("--remaining", type=Path, metavar="FILE",
                        help="write a new TSV of IDs outside the full audit scope, independent of which proofs run")
    parser.add_argument("--traces", type=Path, metavar="FILE",
                        help="write new Core allocation traces after --prove-all succeeds")
    args = parser.parse_args()
    if args.traces and not args.prove_all:
        parser.error("--traces requires --prove-all")
    reports = (args.text, args.collections, args.kvstore, args.kamotsu)
    proving = args.prove_all or args.prove_helpers or args.prove_lemmas
    if not all(reports) and (any(reports) or args.report_controls or not proving):
        parser.error("supply all three coverage reports and --kamotsu, or run a Lean proof mode without reports")
    with tempfile.TemporaryDirectory(prefix="linked-library-coverage-") as tmp:
        work = Path(tmp)
        exe = observer(work, HERE / "text_contracts.rs", args.release)
        packages = {}
        # Each package adds one source directory to the previous closure.
        files = []
        for name, source, report, expected in [
            ("makoto_text", "std/text", args.text, TEXT_DEFS),
            ("makoto_collections", "std/collections", args.collections, COLLECTION_DEFS),
            ("kvstore", "examples/0.2/kvstore", args.kvstore, STORE_DEFS),
        ]:
            directory = work / name
            directory.mkdir()
            files.extend(sorted((ROOT / source / "src").glob("*.mkt")))
            subprocess.run([exe, directory, name, *files], check=True)
            packages[name] = inventory(directory, name, report, expected, args.kamotsu, args.report_controls)
        _, text = packages["makoto_text"]
        _, collections = packages["makoto_collections"]
        _, store = packages["kvstore"]
        compare(text, collections, ("string::",))
        compare(collections, store, ("string::", "collections::"))
        if args.remaining or args.prove_all:
            subprocess.run([native_tool("linked_text"), "makoto_text", "inventory", work / "makoto_text"],
                           check=True, stdout=subprocess.DEVNULL)
            helpers = helper_goals(work / "kvstore", "kvstore", store)
            lemmas = lemma_goals(work / "kvstore", "kvstore", store)
            rows, selected, digests = remaining(work / "kvstore", text, helpers, lemmas)
            print(f"Lean audit scope includes {selected} IDs with {digests} distinct goal digests. "
                  f"{len(store) - selected} IDs remain outside it.")
            if args.prove_all and rows:
                raise ValueError("the linked store has obligations outside the Lean audits")
        if proving:
            prove(work, packages, args)
        if args.prove_all:
            print(f"Lean and leanchecker checked all {len(store)} original kvstore obligation IDs.")
        if args.remaining:
            with args.remaining.open("xb") as output:
                output.write(rows)
        if args.traces:
            with args.traces.open("xb") as output:
                output.write((work / "traces.json").read_bytes())
    print(f"Matched all {len(text)} string statements in collections and all "
          f"{len(collections)} library statements in kvstore.")


if __name__ == "__main__":
    main()
