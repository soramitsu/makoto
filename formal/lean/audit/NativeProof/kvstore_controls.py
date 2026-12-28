"""Check refusal of changed store and library inventories, proofs and raw statements."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import arena_capture
import local_c_direct
import local_stream
from linked_goals import (
    family_proofs, lean_environment, native_tool, observer, project_demo, project_table, prove_models,
    prove_module, reserve_check,
)
from linked_library_coverage import (
    COLLECTION_DEFS, HELPER_PARTS, HERE, MAP, OPERATION_PARTS, ROOT, collection_operations, helper_goals,
    lemma_goals, lemma_proofs,
    inventory as load_inventory, remaining, store_checks, text_checks,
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
    directory.mkdir()
    subprocess.run([exe, directory, "makoto_text", *sorted((ROOT / "std/text/src").glob("*.mkt"))],
                   check=True)
    for path in HERE.glob("Text*.lean.inc"):
        shutil.copyfile(path, directory / path.name)

    def check():
        return text_checks(directory, "makoto_text", directory)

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


def prove_arena(work, env, sanitize):
    """Submit the portable models first, then the live evidence in disposable Lean directories."""
    heaps = arena_capture.audit(work, sanitize, export=True)
    tools = os.environ.copy()
    for tool in ("capture_proofs", "transfer_proofs"):
        if not tools.get(tool.upper()):
            tools[tool.upper()] = str(native_tool(tool))
    for mode, size in (("sources", 399), ("arena", 1), ("plain", 2), ("transfer", 47)):
        with tempfile.TemporaryDirectory(prefix="arena-lean-") as tmp:
            directory = Path(tmp)
            if mode == "sources":
                arena_capture.stage_models(work, directory)
            elif mode == "arena":
                local_c_direct.check(work, env)
                (directory / "arena.json").write_bytes(local_stream.compact(heaps))
            else:
                arena_capture.project_proofs(work, sanitize, directory, mode == "plain")
            names = subprocess.check_output(["bash", HERE / "capture_proofs.sh", "--" + mode],
                                            cwd=directory, env=tools, text=True).splitlines()
            if len(names) != size or len(set(names)) != size:
                raise ValueError("incomplete observer proof list")
            target, local = work, env
            if mode != "sources":
                path = os.pathsep.join([tmp, str(work), env["LEAN_PATH"]])
                target, local = directory, dict(env, LEAN_PATH=path)
            for name in names:
                body = (directory / (name + ".evidence")).read_text(encoding="utf-8")
                prove_module(target, name, "", body, local)
                if mode == "sources":
                    print(f"{name} passed Lean and leanchecker.", flush=True)
            if mode != "sources":
                build = "ASan and UBSan" if sanitize else "ordinary C"
                summary = (HERE / "capture_proofs" / (mode + ".txt")).read_text(encoding="utf-8")
                print(summary.replace("@build@", build), end="", flush=True)


def table_controls(work, release, sanitize):
    env = lean_environment(work)
    prove_models(work, env, "ByteReserve", "ByteCopy", "WideReserve")
    print("Checked byte extension after a successful reservation in Lean and leanchecker.", flush=True)
    get = project_table(work, "--module", "GetAllocation")
    prove_module(work, "GetAllocation", "", get, env)
    print("Checked get, both measured copies, selected bytes and reservation traces. "
          "Rejected eight dataflow changes and distinguished two inverted guards and a false miss.", flush=True)
    prove_module(work, "ReadReserve", "", (HERE / "ReadReserve.lean.inc").read_text(encoding="utf-8"), env)
    search = project_table(work, "--module", "SearchExecution")
    prove_module(work, "SearchRead", "", (HERE / "SearchRead.lean.inc").read_text(encoding="utf-8"), env)
    prove_module(work, "SearchExecution", "", search, env)
    print("Checked hash, equality, first-match lookup and allocation replies. "
          "Rejected four changed loops and proved their counterexamples.", flush=True)
    rejected = int(project_table(work, "--updates"))
    prove_module(work, "TableUpdates", "", (HERE / "TableUpdates.lean.inc").read_text(encoding="utf-8"), env)
    print(f"Checked the table view, writes, refusals and restored reads. Rejected {rejected} changes "
          "to eight table functions.", flush=True)
    demo = project_demo(work, "DemoTable")
    prove_module(work, "DemoTable", "", demo.decode("utf-8"), env)
    print("Reproduced all 29 Core traces from the empty table, writes, saved values and growth decisions.",
          flush=True)
    retry = work / "retry"
    retry.mkdir()
    exe = observer(retry, HERE / "retry_execution.rs", release, execution=True)
    tools = env.copy()
    for tool in ("table_projection", "retry_ledger"):
        if not tools.get(tool.upper()):
            tools[tool.upper()] = str(native_tool(tool))
    command = ["bash", HERE / "retry_execution.sh", "--history", work, "--observer", exe]
    if sanitize:
        command.append("--sanitize")
    subprocess.run(command, env=tools, check=True)
    cases = work / "table_cases"
    cases.mkdir()
    exe = observer(cases, HERE / "table_cases.rs", release, execution=True)
    for tool in ("table_reader", "table_replay", "payload_trace"):
        if not tools.get(tool.upper()):
            tools[tool.upper()] = str(native_tool(tool))
    command = ["bash", HERE / "table_c.sh", "--history", work, "--observer", exe]
    if sanitize:
        command.append("--sanitize")
    subprocess.run(command, env=tools, check=True)
    prove_arena(work, env, sanitize)


def check_store_execution(work, release):
    execution = work / "execution"
    execution.mkdir()
    runner = observer(execution, HERE / "wide_execution.rs", release, execution=True)
    core = work / "core.json"
    subprocess.run([runner, core], check=True)

    # Reserving two slots meets the minimum-capacity contract but changes
    # the first bucket's capacity. Require the state check itself to detect it.
    program = json.loads(core.read_bytes())
    append, = [f for f in program["fns"] if f["name"] == {"module": "collections", "name": "append_entry"}]
    call = append["body"][0]["kind"]["Call"]
    count = call["args"][1]["Value"]["Const"]["Int"]
    callee = program["fns"][call["callee"]["Fn"]]["name"]
    if callee != {"module": "@builtin", "name": "vec_try_reserve<(string::String,Vec<u8>)>"} or (
        count != {"ty": "Usize", "value": "1"}
    ):
        raise ValueError("review the reservation in append_entry")
    count["value"] = "2"
    changed = execution / "overreserve.json"
    changed.write_text(json.dumps(program, sort_keys=True, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    result = subprocess.run([runner, changed], capture_output=True, text=True)
    if not result.returncode or "unexpected store state at step 0" not in result.stderr:
        raise ValueError(f"expected an excessive bucket capacity on the first insert: {result}")
    print("Detected a second slot requested by the first insert.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", action="store_true", help="use release-mode Rust libraries")
    parser.add_argument("--lean", action="store_true", help="check copying, search, update histories and invalid tables in Lean")
    parser.add_argument("--sanitize", action="store_true", help="run generated C growth and rollback tests under ASan and UBSan")
    parser.add_argument("--export-history", type=Path, metavar="DIR",
                        help="retain the Core snapshots, C allocation events and Lean proofs in a new directory")
    args = parser.parse_args()
    if args.export_history is not None and not args.lean:
        parser.error("--export-history requires --lean")
    if args.export_history is not None and args.export_history.exists():
        parser.error("--export-history requires a new directory")
    with tempfile.TemporaryDirectory(prefix="store-controls-") as tmp:
        work = Path(tmp)
        cmd = ["bash", HERE / "linked_text/observe.sh", work]
        if args.release:
            cmd.append("--release")
        definitions = subprocess.check_output(cmd, text=True, env=dict(os.environ, LINKED_TEXT=str(native_tool("linked_text"))))
        check_store_execution(work, args.release)
        if args.sanitize:
            reserve_check("wide_reserve", "--c", work / "process.c", "--sanitize")
        reserve_check("byte_copy", "--c", work / "process.c")
        if args.lean:
            table_controls(work, args.release, args.sanitize)
        for path in HERE.glob("Store*.lean.inc"):
            shutil.copyfile(path, work / path.name)

        def check():
            return store_checks(work, "store-remaining", templates=work)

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
        if args.export_history is not None:
            args.export_history.mkdir()
            for name in ("core.json", "process.c", "retries.json", "allocations.json",
                         "clean.json", "clean_allocations.json", "table_cases.json", "table_requests.json",
                         "table_omissions.json", "payload_owners.json", "arena.json"):
                shutil.copyfile(work / name, args.export_history / name)
            for path in work.glob("*.lean"):
                shutil.copyfile(path, args.export_history / path.name)
    print("Rejected 16 store, 8 text and 18 collection changes and reproduced the original theorem types.")
    print("Detected an omitted ID with a shared digest and rejected overlapping proof selections.")


if __name__ == "__main__":
    main()
