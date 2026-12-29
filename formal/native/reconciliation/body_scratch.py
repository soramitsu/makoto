#!/usr/bin/env python3
"""Check the managed scratch cells in the 97 reached C bodies.

The C model is read as data. The path readers select instructions.
A separate checker enforces the lifetime of each scratch cell, including
the local tuple copies and managed arguments borrowed by execute calls.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re

if __package__:
    from . import nofold_helpers
else:
    import nofold_helpers

if __package__:
    from . import decode_bodies, decode_syntax, execute_bodies
    from . import hidden_dispatch, trajectory, vector_hidden
    from .path_evidence import check, digest, read_regular
else:
    import decode_bodies
    import decode_syntax
    import execute_bodies
    import hidden_dispatch
    import trajectory
    import vector_hidden
    from path_evidence import check, digest, read_regular


def layout(model, functions, spans=None):
    if spans is None:
        spans = vector_hidden.boundaries(model)
    rows = [[name, text, *spans[name.encode()]] for name, text in functions.items()]
    data = (model, trajectory.canonical(rows))
    return json.loads(trajectory.run_checker("reconciliation/scratch_layout", [], data))


def parse(text):
    reader = decode_syntax.Reader(text, True)
    name, _, body = reader.signature()
    return name, text, reader.tokens, decode_syntax.flatten(body)


class Body:
    """Keep the path reader's code and its checked access list together."""

    def __init__(self, row, projected, targets):
        name, self.text, _, self.code = row
        self.name, self.borrow, self.local, self.slots, self.ops = projected
        self.targets = targets
        check(self.name == name and len(self.ops) == len(self.code), "different scratch program")


def programs(rows, meta, targets):
    mode = "nofold" if nofold_helpers.enabled() else "bodies"
    helpers = Path(__file__).with_name("scratch_programs") / "signatures.json"
    data = (trajectory.canonical(rows), trajectory.canonical(meta), helpers.read_bytes(),
            trajectory.canonical(targets))
    result = json.loads(trajectory.run_checker("reconciliation/scratch_programs", [mode], data))
    return [Body(row, projection, targets) for row, projection in zip(rows, result, strict=True)]


def histories(mode, bodies, *groups):
    programs = [[b.name, b.borrow, b.local, b.slots, b.ops] for b in bodies]
    documents = [trajectory.canonical(value) for value in (programs, *groups)]
    return json.loads(trajectory.run_checker("reconciliation/scratch_paths", [mode], documents))


class Fetch:
    """Record exactly the statements requested by the execution reader."""

    def __init__(self, body):
        self.body = body
        self.trace = []

    def __len__(self):
        return len(self.body.code)

    def __getitem__(self, i):
        self.trace.append(i)
        return self.body.code[i]

    def row(self, key, target=None):
        return [self.body.name, key, target, self.trace]

    def finish(self, target=None):
        histories("trace", [self.body], [self.row([], target)])


def trace_input(body, fields, args, *, probe=False):
    parsed = decode_syntax.parse(body.text, True)
    check(parsed[2] == body.code, "different decoder syntax")
    return ("probe" if probe else None), parsed, fields, args


def decode(body, fields, args):
    row = trace_input(body, fields, args, probe=True)
    name, _, indices = decode_bodies.paths([row])[0]
    # A decoder mutation can fail during an access. Replay the observed
    # prefix before checking completeness to preserve the specific refusal.
    target = None if name is None else execute_bodies.symbol(name)
    histories("trace", [body], [[body.name, [], target, indices]])
    check(name is not None, "incomplete decoder trace")


def paths(body, routine, args):
    work = [()]
    while work:
        choices = work.pop()
        reader = execute_bodies.Execution(body.text, True, routine, args, choices)
        check(reader.code == body.code, "different execution syntax")
        path = Fetch(body)
        try:
            check(reader.run(path) and len(reader.guards) == len(choices), "incomplete C execution")
        except execute_bodies.Split:
            check(len(choices) < 16, "unexpected branch depth")
            work.extend((choices+(True,), choices+(False,)))
            continue
        except ValueError as exc:
            # An execution may stop at the first read of a retired cell.
            # Check the failing access before reporting the reader error.
            if "uninitialized" in str(exc):
                path.finish()
            raise
        yield choices, path


def instructions(bodies, tables, requests):
    sites = []
    reached = set()
    examples = {}
    inputs = []
    for pc, word, tag, args, result, values in requests:
        actual, _, _, fields = next(r for group in tables.values() for r in group if word & r[1] == r[2])
        check(actual == tag and args == [(word >> p) % (1 << n) for p, n in fields],
              "different decoder inputs")
        inputs.append(trace_input(bodies[tag], fields, args))
        examples.setdefault(tag, (fields, args))
    observations = decode_bodies.paths(inputs)
    for (pc, word, tag, _, result, values), observed in zip(requests, observations, strict=True):
        name, actual, indices = observed
        check(name is not None, "incomplete decoder trace")
        output = tuple(actual)
        check(decode_bodies.TARGETS[name] == result and tuple(values) == output,
              "different execution inputs")
        sites.append([bodies[tag].name, (pc, word), execute_bodies.symbol(name), indices])
        reached.add((result, output))
    check(len(requests) == len({r[0] for r in requests}) == 971 and len(reached) == 808,
          "incomplete C decoder inventory")
    return sites, sorted(reached), examples


def executions(routines, reached):
    targets = {i: name for name, i in decode_bodies.TARGETS.items()}
    calls = []
    observed = {}
    for index, args in reached:
        name = targets[index]
        decisions = []
        for choices, trace in paths(routines[index], name, args):
            calls.append(trace.row((args, choices)))
            decisions.append(choices)
        observed[(name, args)] = len(decisions)
    return calls, observed


def collect(model, bodies, routines, spans=None):
    check(len(bodies) == 62 and len(routines) == 35, "incomplete C modules")
    rows = [parse(text) for group in (bodies, routines) for _, text in group.values()]
    functions = {name: text for name, text, _, _ in rows}
    check(len(functions) == len(rows), "repeated function")
    targets = [text.splitlines()[0] for _, text in routines.values()]
    meta = layout(model, functions, spans)
    checked = programs(rows, meta, targets)
    n = len(bodies)
    return dict(zip(bodies, checked[:n], strict=True)), dict(zip(routines, checked[n:], strict=True)), meta


def check_controls(dec, routines, meta, examples, reached):
    """Change actual statements, after checking the original pinned bytes."""
    passed = []

    def reject(label, body, old, new, reason, run=None):
        check(body.text.count(old) == 1, "ambiguous scratch control "+label)
        try:
            row = parse(body.text.replace(old, new))
            changed, = programs([row], {body.name: meta[body.name]}, body.targets)
            if run:
                run(changed)
        except ValueError as exc:
            check(reason in str(exc), f"unexpected {label} failure: {exc}")
            passed.append(label)
            return
        raise ValueError("accepted invalid scratch change "+label)

    d = dec[18]
    def unique(pattern, body):
        found = re.findall(pattern, body.text)
        check(len(found) == 1, "missing or ambiguous mutation site in "+body.name)
        return found[0]

    # Locate the temporaries in this emission. Numbering changes when
    # compiling the complete model with a different version of Sail.
    def field(name):
        return unique(r"CONVERT_OF\(lbits, fbits\)\(&(zghz3\d+), "+name+
                      r", UINT64_C\(5\) , true\);", d)

    rd, rn = field("zRd"), field("zRn")
    index = unique(r"sail_unsigned\(&(zghz3\d+), "+rd+r"\);", d)
    reset = f"RECREATE(sail_int)(&{index});"
    reject("missingReset", d, reset, "", "missing or repeated RECREATE")
    reject("wrongResetType", d, reset, reset.replace("sail_int", "lbits"), "wrong managed types")
    reject("earlyRead", d, f"sail_unsigned(&{index}, {rd})",
           f"sail_unsigned(&{index}, {rn})", "read before definition",
           lambda changed: decode(changed, *examples[18]))

    add = routines[8]
    add_args = next(a for i, a in reached if i == 8)

    def run(changed):
        for _, path in paths(changed, add.name[1:].replace("zz", "z"), add_args):
            path.finish()

    create = unique(r"\bCREATE\(ztuple_z8z5bvzCz0z5bv4z9\)\(&zgsz3\d+\);", add)
    kill = create.replace("CREATE", "KILL")
    reject("missingCreation", add, create, "", "no preceding reset", run)
    reject("doubleCreation", add, create, create+"\n"+create, "duplicate CREATE", run)
    reject("missingKill", add, kill, "", "live local tuple", run)
    reject("doubleKill", add, kill, kill+"\n"+kill, "unmatched tuple KILL", run)
    reject("retiredRead", add, "/* conversions */", kill, "read before definition", run)
    vector = routines[24]
    temp = unique(r"CONVERT_OF\(sail_int, mach_int\)\(&(zghz3\d+), zn\);", vector)
    reject("borrowedWrite", vector, f"(&{temp}, zn)", "(&zelements, zn)", "write to borrowed cell")
    updates = re.findall(r"zElem_set\(&(zghz3\d+), \1, zghz3\d+, (zghz3\d+), (zghz3\d+)\);", vector.text)
    check(len(updates) == 2, "missing vector control locations")
    dest, width, value = updates[0]
    reject("aliasedElement", vector, f"{width}, {value});", f"{width}, {dest});",
           "unsafe overlapping arguments")
    shadow = unique(r"struct zFPCRType zghz3\d+;", routines[6])
    reject("wrongShadow", routines[6], shadow, shadow.replace("zFPCRType","zAccessDescriptor"),
           "incorrect shadow type")
    return passed


def audit(snapshot, bodies, routines, tables, requests, *, controls=False, execution=None):
    """Use pinned inputs from decode_bodies.observe. Optionally compare each branch count."""
    return check_model(hidden_dispatch.model(snapshot), bodies, routines, tables, requests,
                       controls=controls, execution=execution)


def check_model(model, bodies, routines, tables, requests, *, spans=None, controls=False, execution=None):
    """Check bodies against this exact translation unit and its index."""
    dec, ex, meta = collect(model, bodies, routines, spans)
    sites, reached, examples = instructions(dec, tables, requests)
    calls, observed = executions(ex, reached)
    if execution is not None:
        expected = {(name, tuple(args)): n for name, rows in execution.items() for args, n, _ in rows}
        check(expected == observed, "different execution branch coverage")
    cells = Counter(t for slots, _ in meta.values() for t in slots.values())
    decoded, executed = histories("coverage", [*dec.values(), *ex.values()], sites, calls)
    expected_cells = {"I": 1194, "B": 489}
    if nofold_helpers.enabled():
        check(digest(model) == nofold_helpers.MODEL, "wrong scratch control")
        expected_cells = {"I": 1214, "B": 509}
    check(cells == expected_cells, "different managed cell counts")
    report = {
        "model_sha256": digest(model),
        "static_cells": {"sail_int": cells["I"], "lbits": cells["B"]},
        "unmanaged_struct_shadows": sum(len(s) for _, s in meta.values()),
        "managed_formals": sum(len(b.borrow) for b in ex.values()),
        "distinct_requests": len(reached),
        "checked_branch_counts": execution is not None,
        "decode": decoded, "execute": executed,
    }
    if controls:
        report["controls"] = check_controls(dec, ex, meta, examples, reached)
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bundle", type=Path, required=True, help="pinned trajectory.json")
    p.add_argument("--sail", type=Path, required=True)
    p.add_argument("--snapshot", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True, help="new JSON output file")
    p.add_argument("--controls", action="store_true")
    args = p.parse_args()
    base = trajectory.with_handlers(trajectory.checked(
        read_regular(args.bundle, trajectory.MAX_SOURCE, "invalid trajectory bundle")))
    raw, evidence, inputs = decode_bodies.observe(base, args.sail, args.snapshot)
    check(digest(raw) == decode_bodies.SOURCES, "changed body sources")
    check(digest(evidence) == decode_bodies.OBSERVATIONS, "changed execution observations")
    report = audit(args.snapshot, *inputs, controls=args.controls, execution=json.loads(evidence)["execution"])
    report["observations_sha256"] = digest(evidence)
    with args.out.open("xb") as f:
        f.write(trajectory.canonical(report))
    print(f"Checked 97 C functions and {report['execute']['counts']['paths']} execution paths.")
    if args.controls:
        print(f"Rejected {len(report['controls'])} altered cell histories.")


if __name__ == "__main__":
    main()
