"""Invert one generated branch and exchange its returns without changing the reply."""
import argparse
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

import arena_capture
from local_assign_controls import edit
import local_guard_capture as guard
import plain_capture
from retry_c import require
import table_cases_c

ORIGINAL = "(v5).tag == UINT32_C(1)"
CHANGED = "(v5).tag == UINT32_C(0)"


def invert(code: str) -> str:
    """Change only the final conditional in the pinned mk_fn29."""
    before = """if ((v5).tag == UINT32_C(1)) {
        return 0;
    }
    else {
        return 1;
    }"""
    after = """if ((v5).tag == UINT32_C(0)) {
        return 1;
    }
    else {
        return 0;
    }"""
    return edit(code, "mk_fn29", before, after)


def compare(rows, owners, record, marks, actual, reference):
    # Restore just the outcome bit of each site 5. The row, position,
    # allocation clock, site number and all other decisions must agree.
    fixed = [[(pos, tick, site, 1-bit if site == 5 else bit) for pos, tick, site, bit in path]
             for path in actual]
    require(fixed == reference, "unexpected changes outside the inverted branch")
    guard.decode(rows, owners, record, marks, fixed)
    rejected = []
    for n, (original, changed) in enumerate(zip(fixed, actual, strict=True), 1):
        if original == changed:
            continue
        # Keep all other rows corrected to exercise each independent
        # rejection instead of stopping at the first changed call.
        test = fixed.copy()
        test[n-1] = changed
        try:
            guard.decode(rows, owners, record, marks, test)
        except ValueError as exc:
            if str(exc) != f"wrong guard path at call {n}":
                raise
            rejected.append(n)
        else:
            raise ValueError(f"accepted inverted branch at call {n}")
    require(len(rejected) == 15 and sum(owners["calls"][i-1]["error"] for i in rejected) == 5,
            "wrong number of changed appends or refusals")


def observe(work: Path):
    rows, owners = arena_capture.inputs(work)
    commands = table_cases_c.inputs(rows).splitlines()[1:]
    with TemporaryDirectory(prefix="table-guard-variant-") as tmp:
        directory = Path(tmp)
        code, fixture = guard.prepare(directory, work)
        sites = guard.SITES.copy()
        require(sites.pop(("mk_fn29", ORIGINAL, "{")) == 5, "review guard numbering")
        sites["mk_fn29", CHANGED, "{"] = 5
        original = guard.instrument(code)
        variant = guard.instrument(invert(code), conditions=sites)
        shutil.copyfile(guard.HERE / "local_guard_observe.c", directory / "local_guard_observe.c")
        (directory / "table_cases.c").write_text(guard.instrument(fixture, True))
        arena = directory / "arena_observe.c"
        arena.write_text(plain_capture.fresh_slots(arena.read_text()))

        def run(source, sanitize):
            (directory / "process.c").write_text(source)
            arena_capture.build(directory, sanitize, True, True)
            record, _, _, _, marks, guards = guard.observe(directory, rows, owners, commands, "Fresh")
            return record, marks, guards

        for sanitize in (False, True):
            before, events, reference = run(original, sanitize)
            guard.decode(rows, owners, before, events, reference)
            record, marks, actual = run(variant, sanitize)
            require(events == marks and before["markers"] == record["markers"],
                    "changed event order around the swapped returns")
            compare(rows, owners, record, marks, actual, reference)
            build = "ASan and UBSan" if sanitize else "ordinary C"
            print(f"Both fresh-slot runs passed the 35-call byte and address checks with {build}. "
                  "Only site 5 differed. Rejected all 10 changed appends and 5 changed refusals.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", type=Path, required=True)
    args = parser.parse_args()
    observe(args.history)
