"""Check refusal of changed store and library inventories, proofs and raw statements."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

import text_contracts as text
from collection_lemmas import lemma_goals, lemma_proofs
from kvstore_decrease import HERE, MAP, ROOT, observe, remaining_store
from linked_goals import family_proofs, lean_environment, observer, prove_module
from linked_library_coverage import (
    COLLECTION_DEFS, HELPER_PARTS, OPERATION_PARTS, collection_operations, helper_goals,
    inventory as load_inventory, remaining,
)


def reject(check, path, before, after, reason):
    data = path.read_bytes()
    if data.count(before) != 1 or before == after:
        raise ValueError(f"expected one mutation site in {path.name}")
    try:
        path.write_bytes(data.replace(before, after))
        check()
    except ValueError as error:
        if reason not in str(error):
            raise
    else:
        raise ValueError(f"accepted change to {path.name}, expected {reason}")
    finally:
        path.write_bytes(data)


def text_controls(work, exe):
    directory = work / "text"
    text.observe(exe, directory, "makoto_text", ["std/text"])
    for path in HERE.glob("Text*.lean.inc"):
        shutil.copyfile(path, directory / path.name)

    def check():
        _, goals = text.string_goals(directory, "makoto_text")
        return text.proofs(goals, directory)

    original = check()
    inventory = directory / "inventory.tsv"
    first, second, *_ = inventory.read_bytes().splitlines(keepends=True)
    for changed in (second, second + second, second + first):
        reject(check, inventory, first + second, changed, "changed text inventory")
    raw = directory / "statements"
    data = raw.read_bytes()
    reject(check, raw, data, data[:-1], "incorrect statement count")
    reject(check, raw, data, b" " + data, "incorrect goal digest")

    transfer = directory / "TextTransfer.lean.inc"
    reject(check, transfer, b"string::transfer#d.spec_wf.1", b"string::transfer#d.spec_wf.2",
           "repeated text obligation")
    reject(check, transfer, b"theorem transferValid :", b"private theorem transferValid :", "missing text proof")
    reject(check, transfer, b"checkNativeProofAxioms ``appendValid", b"", "missing checkNativeProofAxioms")
    if check() != original:
        raise ValueError("restored inputs produced different text theorems")


def helper_controls(work, exe, linked_definitions, lean):
    directory = work / "collections"
    directory.mkdir()
    files = [f for name in ("text", "collections")
             for f in sorted((ROOT / "std" / name / "src").glob("*.mkt"))]
    subprocess.run([exe, directory, "makoto_collections", *files], check=True)
    definitions, goals = load_inventory(directory, "makoto_collections", None, COLLECTION_DEFS)
    for path in HERE.glob("Collection*.lean.inc"):
        shutil.copyfile(path, directory / path.name)

    def check():
        selected = helper_goals(directory, "makoto_collections", goals)
        return family_proofs(selected, directory, "Collection", HELPER_PARTS)

    original = check()
    inventory = directory / "inventory.tsv"
    capacity = b"collections::append_entry#s8.precondition.1"
    row = next(line for line in inventory.read_bytes().splitlines(keepends=True)
               if line.startswith(capacity + b"\t"))
    reject(check, inventory, row, b"", "changed makoto_collections helper inventory")
    template = directory / "CollectionAppend.lean.inc"
    reject(check, template, capacity, b"collections::append_entry#s7.postcondition.1",
           "repeated collection obligation")
    reject(check, template, b"theorem pushCapacity :", b"private theorem pushCapacity :",
           "missing collection proof")
    reject(check, template, b"checkNativeProofAxioms ``pushCapacity", b"", "missing checkNativeProofAxioms")
    if check() != original:
        raise ValueError("restored inputs produced different collection theorems")
    lemma_controls(directory, goals)
    standalone_controls(directory, goals)
    if lean:
        env = lean_environment(work)
        checks = (HERE / "CollectionCounterexamples.lean.inc").read_text(encoding="utf-8")
        prove_module(work, "Counterexamples", definitions, checks, env)
        prove_module(work, "StoreCounterexamples", linked_definitions, checks, env)
        print("Checked misplaced keys, shadowed entries and deletion with duplicate keys in both packages.")


def standalone_controls(directory, goals):
    # The standalone package also contains string goals and the table
    # conclusions that are proved in StoreLookup and StoreWrites when linked.
    package = "makoto_collections"
    inventory = directory / "inventory.tsv"
    rows = inventory.read_bytes().splitlines(keepends=True)
    for name in (b"string::transfer#d.spec_wf.1", b"collections::table_hit#d.lemma.1"):
        row = next(line for line in rows if line.startswith(name + b"\t"))
        reject(lambda: load_inventory(directory, package, None, COLLECTION_DEFS),
               inventory, row, b"", "changed makoto_collections inventory")

    for part in OPERATION_PARTS:
        path = HERE / f"Store{part}.lean.inc"
        shutil.copyfile(path, directory / path.name)
    strings = {k: v for k, v in goals.items() if k.startswith("string::")}
    helpers = helper_goals(directory, package, goals)
    lemmas = lemma_goals(directory, package, goals)

    def check():
        return collection_operations(goals, strings, helpers, lemmas, directory)

    original = check()
    reject(check, directory / "StoreLookup.lean.inc", b"collections::table_hit#d.lemma.1",
           b"collections::include_zero#d.lemma.1", "unknown or repeated store obligation")
    reject(check, directory / "StoreExamples.lean.inc", b"theorem emptyShape :",
           b"private theorem emptyShape :", "missing store proof")
    if check() != original:
        raise ValueError("restored inputs produced different standalone table theorems")


def lemma_controls(directory, goals):
    def check():
        selected = lemma_goals(directory, "makoto_collections", goals)
        return lemma_proofs(selected, directory)

    original = check()
    inventory = directory / "inventory.tsv"
    rows = inventory.read_bytes().splitlines(keepends=True)
    # The same formula is needed at two independent sites. A digest-only
    # comparison would miss the loss of one of these IDs.
    read = b"collections::untouched_cell#d.spec_wf.1"
    earlier = b"collections::other_cell#d.spec_wf.1"
    cell = next(row for row in rows if row.startswith(read + b"\t"))
    other = next(row for row in rows if row.startswith(earlier + b"\t"))
    if cell.split(b"\t")[2] != other.split(b"\t")[2]:
        raise ValueError("expected equal formulas for the two cell checks")
    changed = "changed makoto_collections lemma inventory"
    reject(check, inventory, cell, other, changed)
    reject(check, inventory, cell, cell + cell, changed)
    first, second = [row for row in rows if row.startswith(b"collections::include_zero#")]
    reject(check, inventory, first + second, second + first, changed)

    push = directory / "CollectionPushLemmas.lean.inc"
    reject(check, push, read, earlier, "unknown or repeated collection obligation")
    valid = directory / "CollectionValidityLemmas.lean.inc"
    reject(check, valid, b"theorem includeZeroResult :", b"private theorem includeZeroResult :",
           "missing collection proof")
    reject(check, valid, b"theorem includeZeroResult :",
           b"variable (extra : False)\ninclude extra\ntheorem includeZeroResult :", "section parameters")
    # The existing table conclusion cannot take the place of a branch assertion.
    table = directory / "CollectionTablePush.lean.inc"
    reject(check, table, b"collections::pushed_table#s5.assert.1", b"collections::pushed_table#d.lemma.1",
           "unknown or repeated collection obligation")
    ranges = directory / "CollectionTableRange.lean.inc"
    reject(check, ranges, b"@bounds@", b"True", "missing unique theorem type")
    reject(check, ranges, b"checkNativeProofAxioms ``definedAtSite", b"", "missing checkNativeProofAxioms")
    reject(check, ranges, b"run_cmd do", b"def ignored : Lean.Elab.Command.CommandElabM Unit := do",
           "missing checkNativeProofAxioms")
    if check() != original:
        raise ValueError("restored inputs produced different lemma theorems")


def scope_controls(work):
    # One omitted site must show up even if a different family already
    # covers its exact goal digest. An overlap must fail before reporting.
    rows = (work / "inventory.tsv").read_bytes().splitlines(keepends=True)
    by_id = {row.split(b"\t")[0].decode(): row for row in rows}
    strings = {name: row for name, row in by_id.items() if name.startswith("string::")}
    helpers = helper_goals(work, "kvstore", by_id)
    lemmas = lemma_goals(work, "kvstore", by_id)
    site = "collections::untouched_cell#d.spec_wf.1"
    missing = lemmas.pop(site)
    outside, selected, _ = remaining(work, strings, helpers, lemmas)
    if outside != missing or selected != len(rows) - 1:
        raise ValueError("omitted collection site not reported exactly once")
    lemmas[site] = helpers[site] = missing
    try:
        remaining(work, strings, helpers, lemmas)
    except ValueError as error:
        if str(error) != f"overlapping proof selection for {site}":
            raise
    else:
        raise ValueError("counted the same collection site twice")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", action="store_true", help="use release-mode Rust libraries")
    parser.add_argument("--lean", action="store_true", help="also check the three invalid table examples in Lean")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="store-controls-") as tmp:
        work = Path(tmp)
        definitions = observe(work, args.release)
        for path in HERE.glob("Store*.lean.inc"):
            shutil.copyfile(path, work / path.name)

        def check():
            return remaining_store(work, definitions, templates=work)

        original = check()

        # Success consumes the saved tail. Failure preserves the old head.
        # Swapping these two targets keeps the number of obligations unchanged.
        success = b"kvstore::undo#s34.postcondition.4"
        failure = b"kvstore::undo#s34.postcondition.5"
        inventory = work / "inventory.tsv"
        rows = inventory.read_bytes().splitlines(keepends=True)
        first, second = [row for row in rows if row.split(b"\t")[0] in (success, failure)]
        for changed in (second, second + second, second + first):
            reject(check, inventory, first + second, changed, "changed kvstore module inventory")

        template = work / "StoreUndo.lean.inc"
        reject(check, template, success, failure, "repeated store obligation")
        reject(check, template, b"theorem finalHistory :", b"private theorem finalHistory :", "missing store proof")
        reject(check, template, b"checkNativeProofAxioms ``finalHistory", b"", "missing checkNativeProofAxioms")

        target = work / (success.decode() + ".goal")
        other = work / (failure.decode() + ".goal")
        digest, statement = target.read_bytes().split(b"\n", 1)
        reject(check, target, statement, statement + b" ", "incorrect goal digest")
        reject(check, target, digest, b"sha256:" + b"0" * 64, "review the changed")
        reject(check, target, target.read_bytes(), other.read_bytes(), "review the changed")

        caller = b"main::show#s12.variant.1"
        row = next(line for line in rows if line.startswith(caller + b"\t"))
        reject(check, inventory, row, b"", "changed main module inventory")
        demo = work / "StoreDemo.lean.inc"
        reject(check, demo, caller, b"main::show#s4.variant.1", "repeated store obligation")
        reject(check, demo, b"theorem hitResult :", b"private theorem hitResult :", "missing store proof")
        reject(check, demo, b"checkNativeProofAxioms ``hitResult", b"", "missing checkNativeProofAxioms")
        # A line-based matcher alone would count these theorems and checks
        # even though Lean sees only a comment.
        data = demo.read_bytes()
        reject(check, demo, data, b"/-\n" + data + b"\n-/", "block comments")

        bucket = f"{MAP}::try_get_clone#s2.bounds.1".encode()
        row = next(line for line in rows if line.startswith(bucket + b"\t"))
        reject(check, inventory, row, row + row, f"changed {MAP} module inventory")
        # A return site already covered in StoreLookup cannot fill a second slot.
        reject(check, work / "StoreMapGet.lean.inc", bucket,
               f"{MAP}::try_get_clone#s18.postcondition.1".encode(), "repeated store obligation")
        if check() != original:
            raise ValueError("restored inputs produced different Lean theorems")
        scope_controls(work)
        libraries = work / "libraries"
        libraries.mkdir()
        exe = observer(libraries, HERE / "text_contracts.rs", args.release)
        text_controls(libraries, exe)
        helper_controls(libraries, exe, definitions, args.lean)
    print("Rejected 16 store, 8 text and 18 collection changes and reproduced the original theorem types.")
    print("Detected an omitted ID with a shared digest and rejected overlapping proof selections.")


if __name__ == "__main__":
    main()
