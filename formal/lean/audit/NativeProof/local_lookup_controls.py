"""Execute three changed C paths that preserve all table replies and descriptors."""
import argparse
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

import arena_capture
import local_guard_capture as guard
import local_limit_capture as limits
import local_lookup_capture as lookup
import local_wire
import plain_capture
from retry_c import require
import table_cases_c


def replace(source, old, new):
    require(source.count(old) == 1, "ambiguous caller mutation")
    return source.replace(old, new)


def rejected(test, message):
    try:
        test()
    except ValueError as exc:
        require(str(exc) == message, f"unexpected rejection ({exc})")
    else:
        raise ValueError(f"missed control ({message})")


def lookup_edits(rows, record, sites, swap):
    # Compare each changed event in isolation, keeping the other observations
    # from this process. The pointers change between executions.
    fixed, changed = sites.copy(), []
    for i, event in enumerate(sites):
        if swap and event[0] == "C":
            require(event[3] != event[4], "comparison operands alias")
            fixed[i] = [*event[:3], event[4], event[3], *event[5:]]
        elif not swap and event[0] == "E" and event[7] == 0:
            require(event[6] == event[4]+1, "wrong overshoot")
            fixed[i] = [*event[:6], event[4], *event[7:]]
        else:
            continue
        changed.append(i)
    expected = 38 if swap else 19
    require(len(changed) == expected, "incomplete lookup control")
    lookup.decode(rows, record, fixed)
    label = "comparison" if swap else "caller result"
    for i in changed:
        altered = fixed.copy()
        altered[i] = sites[i]
        rejected(lambda: lookup.decode(rows, record, altered), f"wrong {label} at call {sites[i][1]}")


def replacement_edits(record):
    actual = record["limits"]
    corrected = []
    changed = []
    for i, group in enumerate(actual):
        if group and group[0][0] == 31:
            _, j, n, bit = group[0]
            require(j < n and j % n == j and not bit, "wrong replacement fallback")
            changed.append(i)
            group = [(31, j, n, 1), *group[1:]]
        corrected.append(group)
    require(len(changed) == 6, "incomplete replacement control")
    limits.check(record, corrected)
    for i in changed:
        altered = corrected.copy()
        altered[i] = actual[i]
        rejected(lambda: limits.check(record, altered), f"wrong generated conditions at call {i+1}")


def observe(work, sanitize):
    rows, owners = arena_capture.inputs(work)
    commands = table_cases_c.inputs(rows).splitlines()[1:]
    with TemporaryDirectory(prefix="table-lookup-controls-") as tmp:
        directory = Path(tmp)
        code, fixture = guard.prepare(directory, work)
        fixture = lookup.prepare(directory, guard.instrument(fixture, True))
        shutil.copyfile(guard.HERE / "local_guard_observe.c", directory / "local_guard_observe.c")
        code = limits.prepare(directory, guard.instrument(code))
        arena = directory / "arena_observe.c"
        arena.write_text(plain_capture.fresh_slots(arena.read_text()))

        # Only equality matters to the caller. The sign reversal is invisible.
        reverse = replace(fixture, "lookup_compare(k.ptr, key.f0.ptr, k.len)",
                          "lookup_compare(key.f0.ptr, k.ptr, k.len)")
        # A missing key never uses at as an index. All hits are untouched.
        overshoot = replace(fixture, "int hit = at < c->len;",
                            "if (at == c->len) ++at;\n        int hit = at < c->len;")
        # Replacement always satisfies v1 < len. Force the safe fallback
        # v1 % len, which selects the same value position on every hit.
        fallback = replace(code, "!!((v1) < ((*v0)).len)", "!!((v1) >= ((*v0)).len)")
        for changed_code, caller in ((code, reverse), (code, overshoot), (fallback, fixture)):
            (directory / "table_cases.c").write_text(caller)
            (directory / "process.c").write_text(changed_code)
            arena_capture.build(directory, sanitize, True, True)
            record, _, _, _, marks, guards = guard.observe(directory, rows, owners, commands,
                                                           "Fresh", limits=True)
            record["guards"] = guard.decode(rows, owners, record, marks, guards)
            sites = lookup.parse(local_wire.lines(record["wire"][1]))
            if changed_code == fallback:
                lookup.decode(rows, record, sites)
                replacement_edits(record)
                bounds = [[t for t in tests if t[0] != 41] for tests in record["limits"]]
            else:
                limits.check(record, record["limits"])
                lookup_edits(rows, record, sites, caller == reverse)
                if caller == reverse:
                    swapped = record
                    swapped["comparisons"] = lookup.comparisons(sites)
                else:
                    stops = [(event[6], event[7]) for event in sites if event[0] == "E"]
        build = "ASan and UBSan" if sanitize else "ordinary C"
        print(f"Three variants passed all 35 existing descriptor and reply checks with {build}. "
              "Rejected 38 swapped comparisons, 19 overshot misses and 6 changed replacement tests.",
              flush=True)
        return swapped, stops, bounds


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", type=Path, required=True)
    args = parser.parse_args()
    for sanitize in (False, True):
        observe(args.history, sanitize)
