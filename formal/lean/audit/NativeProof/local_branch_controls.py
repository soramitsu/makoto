"""Check the scalar operands and changed branches of the direct helpers."""
import argparse
from pathlib import Path

import arena_capture
import local_assign
import local_control
from local_assign_controls import edit
import local_guard_capture
import local_guard_variant
import local_scope
from retry_c import require


def variants(work):
    code, caller = local_scope.instrument(work)
    paths, tree = local_assign.explore(code, caller)
    # The live variant returns the same Boolean. The second edit would
    # misreport a refusal as success and vice versa, so only project it.
    changed = (local_guard_variant.invert(code),
               edit(code, "mk_fn22", "v18 = !(v17);", "v18 = v17;"))
    result = []
    for source in changed:
        copies, other = local_assign.explore(source, caller)
        require(copies == paths and other != tree, "expected only the control tree to change")
        result.append(other)
    require(result[0] != result[1], "indistinguishable branch variants")
    return result


def malformed(work):
    code, caller = local_scope.instrument(work)
    cases = [
        ("mk_fn28", "v3 = v2;", "v3 = ok;", "unavailable scalar mk_fn28.ok"),
        ("mk_fn28", "v3 = v2;", "v3 = v4;", "uninitialized control register 2804"),
        ("mk_fn28", "v3 = v2;", "v3 = v6;", "incorrect scalar type for mk_fn28.v6"),
        ("mk_fn28", "v2 = ok;", "v2 = ok; v2 = 1;", "multiple statements in mk_fn28"),
        ("mk_fn29", "(void)&v6;", "(void)&v6; v6 = 1;", "multiple statements in mk_fn29"),
        ("mk_fn28", "&ok);", "&v4);", "unexpected growth operand"),
        ("mk_fn29", "(v5).tag == UINT32_C(1)", "(v5).tag == UINT32_C(2)", "unknown guard in mk_fn29"),
        ("mk_fn22", "v18 = !(v17);", "v18 = !(v99);", "unavailable scalar mk_fn22.v99"),
        ("mk_fn22", "v6 = mk_fn27", "v6 = mk_fn26", "unsupported scalar expression in mk_fn22"),
        ("mk_fn22", "v17 = v16;", "v17 = v18;", "uninitialized control register 2218"),
    ]
    for fn, old, new, reason in cases:
        source = edit(code, fn, old, new)
        try:
            local_assign.explore(source, caller)
        except ValueError as exc:
            require(str(exc) == reason, f"unexpected rejection for {new} ({exc})")
        else:
            raise ValueError(f"accepted bad control operand in {fn}")
    return len(cases)


def render(work, records=None):
    # Index the guards from the projected program in C evaluation order.
    # The previous bucket contents, not the reply bytes, determine a hit.
    rows, owners = arena_capture.inputs(work)
    bodies = local_assign.functions(*local_scope.instrument(work))
    labels = {site: (fn, cond) for (fn, cond, _), site in local_guard_capture.SITES.items()}
    lines = ["call\tstep\tsamples_before\tsite\tfunction\tcondition\ttaken\tinverted_variant\n"]
    contents = [[] for _ in range(4)]
    for n, (row, call) in enumerate(zip(rows, owners["calls"], strict=True), 1):
        slot = 0
        for byte in row["key"]:
            slot = (slot*3+byte) % 4
        insert = row["op"] == "insert"
        hit = any(key == row["key"] for key, _ in contents[slot])
        ok = not call["error"] if insert and not hit else None
        control = local_control.Control(insert, hit, ok)
        local_assign.path(bodies, control)
        if records is not None:
            for record in records.values():
                require(control.order == record["interleave"][n-1], f"wrong observed order on call {n}")
        samples = step = 0
        for site, taken in control.order:
            if not site:
                samples += 1
                continue
            step += 1
            fn, cond = labels[site]
            changed = 1-taken if site == 5 else taken
            lines.append(f"{n}\t{step}\t{samples}\t{site}\t{fn}\t{cond}\t{taken}\t{changed}\n")
        contents = row["buckets"]
    require(len(lines) == 263, "incomplete guard index")
    return "".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", required=True, type=Path)
    parser.add_argument("--observe", action="store_true")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", type=Path)
    group.add_argument("--check", type=Path)
    args = parser.parse_args()
    print(f"Rejected {malformed(args.history)} malformed scalar projections.")
    print(f"Found {len(variants(args.history))} changed control trees with identical descriptor paths.")
    index = render(args.history)
    if args.write:
        with args.write.open("x", encoding="ascii") as output:
            output.write(index)
    if args.check:
        require(args.check.read_bytes() == index.encode("ascii"), "changed guard index")
    if args.observe:
        for sanitize in (False, True):
            captured = local_guard_capture.capture(args.history, sanitize)
            require(render(args.history, captured) == index, "changed guard decisions")
        local_guard_variant.observe(args.history)
        print("Matched the guard index to all six executions.")
