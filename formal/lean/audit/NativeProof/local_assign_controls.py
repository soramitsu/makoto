"""Check edits to the pinned C. Only the seven copies with unchanged roots may run."""
import argparse
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import arena_capture
import header_capture
import local_assign
import local_capture
import local_scope
import plain_capture
from retry_c import exact, require
import table_cases_c
import transfer_capture

# Bypass a copy of the same descriptor. Only these statements enter
# the live test. Each row also records the expected path and changed edge.
COPIES = (
    ("mk_fn30", "return v5;", "return v4;", 3, 15, [(14, 0)], [(13, 0)]),
    ("mk_fn31", "return v7;", "return v6;", 3, 17, [(16, 0)], [(15, 0)]),
    ("mk_fn32", "return v5;", "return v4;", 4, 29, [(28, 0), (28, 1)], [(27, 0), (27, 1)]),
    ("mk_fn22", "v12 = (mk_opt_mk_vec_uint8_t){ .tag = 1, .value = v11 };",
     "v12 = (mk_opt_mk_vec_uint8_t){ .tag = 1, .value = v10 };", 3, 19, [(18, 0)], [(17, 0)]),
    ("mk_fn24", "v15 = (mk_opt_mk_vec_uint8_t){ .tag = 1, .value = v14 };",
     "v15 = (mk_opt_mk_vec_uint8_t){ .tag = 1, .value = v13 };", 4, 37, [(36, 0)], [(35, 0)]),
    ("mk_fn24", "mk_vec_uint8_t previous = v10.f1;", "mk_vec_uint8_t previous = v9.f1;",
     4, 33, [(30, 1)], [(29, 1)]),
    ("mk_fn24", "v10.f1 = v12;", "v10.f1 = v11;", 4, 34, [(30, 0), (32, 0)], [(30, 0), (31, 0)]),
)


def edit(code, fn, old, new):
    # The same return or assignment can occur in several helpers.
    body, = re.finditer(rf"^(?:static )?\w+ {fn}\([^\n]*\) \{{\n.*?^\}}$", code, re.M | re.S)
    require(body[0].count(old) == 1, f"ambiguous assignment control in {fn}")
    return code[:body.start()] + body[0].replace(old, new) + code[body.end():]


def roots(path):
    """Label each field by the input, save or initializer it ultimately came from."""
    seen, result = {}, []
    for site, fields in path:
        row = []
        for position, (source, index) in enumerate(fields):
            if not source:
                row.append((site, position))
            else:
                require(source in seen and 0 <= index < len(seen[source]), "missing earlier copy")
                row.append(seen[source][index])
        seen[site] = row
        result.append(row)
    return result


def controls(work: Path):
    """Return the fifteen altered branches as (kind, complete path) pairs for Lean."""
    code, caller = local_scope.instrument(work)
    baseline = local_assign.extract(code, caller)
    require(len(baseline) == 5, "incomplete C assignment projection")
    changed = []

    def check(fn, old, new, kind, site, before, after, *, same=True):
        paths = local_assign.extract(edit(code, fn, old, new), caller)
        # Check the exact source and field, including the other half
        # of a pair. No other observation or path should change.
        expected = baseline.copy()
        row = expected[kind] = baseline[kind].copy()
        position, = [j for j, (s, _) in enumerate(row) if s == site]
        require(exact(row[position][1], before), f"changed original source at site {site}")
        require(before != after, f"ineffective control at site {site}")
        row[position] = (site, after)
        require(exact(paths, expected), f"wrong redirected copy at site {site}")
        require((roots(paths[kind]) == roots(baseline[kind])) == same, f"wrong roots at site {site}")
        changed.append((kind, paths[kind]))

    for case in COPIES:
        check(*case)

    # Select the incoming value instead of the old one, return the
    # empty replacement, or drop the uncleared copy of the entry.
    check("mk_fn30", "v4 = previous;", "v4 = v1;", 3, 13, [(11, 0)], [(12, 0)], same=False)
    check("mk_fn24", "v13 = previous;", "v13 = v12;", 4, 35, [(33, 0)], [(32, 0)], same=False)
    check("mk_fn24", "mk_drop_mk_s6(&(v10));", "mk_drop_mk_s6(&(v9));", 4, 39,
          [(34, 0), (34, 1)], [(29, 0), (29, 1)], same=False)

    # Caller edits affect multiple paths. Check the other paths too.
    fixture = edit(caller, "main", "mk_fn22(&table, key, value)", "mk_fn22(&table, key, key.f0)")
    paths = local_assign.extract(code, fixture)
    expected = [row.copy() for row in baseline]
    for kind in (1, 2, 3):
        require(expected[kind][3] == (4, [(2, 0)]), "wrong value argument")
        expected[kind][3] = (4, [(1, 0)])
        require(roots(paths[kind])[3] == [(1, 0)], "value did not come from the key")
        changed.append((kind, paths[kind]))
    require(exact(paths, expected), "wrong paths for redirected value argument")

    # Drop the empty value initializer instead of the borrowed query.
    # On a successful erase the earlier drop of the stored key stays intact.
    fixture = edit(caller, "main", "mk_drop_mk_s5(&key);", "mk_drop_mk_vec_uint8_t(&value);")
    paths = local_assign.extract(code, fixture)
    expected = [row.copy() for row in baseline]
    for kind in (0, 4):
        i = expected[kind].index((40, [(1, 0)]))
        require(expected[kind][i+1] == (41, [(40, 0)]), "wrong caller key wrapper")
        expected[kind][i:i+2] = [(41, [(2, 0)])]
        require(roots(paths[kind])[i] == [(2, 0)], "wrong caller drop source")
        changed.append((kind, paths[kind]))
    require(exact(paths, expected), "wrong paths for redirected caller drop")

    for fn, old, new, reason in [
        ("mk_fn22", "(mk_s6){ v1, v2 }", "(mk_s6){ v2, v1 }", "wrong type for v2 in mk_fn22"),
        ("mk_fn24", "v14 = v13;", "v14 = previous;", "unavailable previous in mk_fn24"),
        ("mk_drop_mk_s6", "&(x->f1)", "&(x->f0)", "wrong type for x->f0 in mk_drop_mk_s6"),
    ]:
        source = edit(code, fn, old, new)
        try:
            local_assign.extract(source, caller)
        except ValueError as exc:
            require(str(exc) == reason, f"unexpected rejection in {fn} ({exc})")
        else:
            raise ValueError(f"accepted malformed operand in {fn}")
    return changed


def observe(work: Path):
    rows, owners = arena_capture.inputs(work)
    commands = table_cases_c.inputs(rows).splitlines()[1:]
    with TemporaryDirectory(prefix="table-copies-") as tmp:
        directory = Path(tmp)
        source = transfer_capture.prepare(directory, work)
        caller = (directory / "table_cases.c").read_text()
        parts = header_capture.prepare(directory, source, caller)
        code, fixture = local_capture.prepare(directory, *parts)
        for case, (fn, old, new, *_) in enumerate(COPIES, 1):
            # Keep the saved vector in scope after the selected assignment.
            ty = "mk_vec_uint8_t " if old.startswith("mk_vec_uint8_t previous") else ""
            decl = ty + "previous; " if ty else ""
            branch = (f"if (variant == {case}) {{ ++changes; {new.removeprefix(ty)} }} "
                      f"else {{ {old.removeprefix(ty)} }}")
            code = edit(code, fn, old, decl + branch)
        for anchor, prefix in [
            ("#define main store_entry", "static size_t variant, changes;\n"),
            ("    for (row = 1; row <= count; ++row) {", "    variant = number();\n"),
            ("        CHECK(old.tag == hit);", "        CHECK(changes == number()); changes = 0;\n"),
        ]:
            require(fixture.count(anchor) == 1, "review assignment harness")
            fixture = fixture.replace(anchor, prefix + anchor)
        (directory / "process.c").write_text(code)
        (directory / "table_cases.c").write_text(fixture)
        arena = directory / "arena_observe.c"
        arena.write_text(plain_capture.fresh_slots(arena.read_text()))
        for sanitize in (False, True):
            arena_capture.build(directory, sanitize, True, True)
            hits = 0
            for case, (_, _, _, kind, *_) in enumerate(COPIES, 1):
                op = "insert" if kind == 3 else "remove"
                # Check the counter on each call, including misses and empty replies.
                expected = [int(row["op"] == op and row["previous"] is not None) for row in rows]
                data = [f"{cmd} {count}" for cmd, count in zip(commands, expected, strict=True)]
                data[0] = f"{case} " + data[0]
                raw, _, frames, _ = header_capture.observe(directory, rows, owners, data, "Fresh", combined=True)
                record = header_capture.decode(rows, owners, raw, frames)
                local_capture.decode(rows, owners, record, raw["locals"])
                hits += sum(expected)
            require(hits == 58, "wrong assignment coverage")
            mode = "ASan and UBSan" if sanitize else "ordinary C"
            print(f"All 7 equal-root variants passed the 35-call observations with {mode}. "
                  f"Reached {hits} changed statements in fresh slots.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", required=True, type=Path)
    parser.add_argument("--observe", action="store_true", help="also run the seven copies with unchanged roots")
    args = parser.parse_args()
    cases = controls(args.history)
    print(f"Detected {len(cases)} changed paths from 12 C edits, including 7 with unchanged roots.")
    print("Rejected swapped field types, an expired local and a mistyped destructor operand.")
    if args.observe:
        observe(args.history)
