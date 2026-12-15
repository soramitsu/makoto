"""Exercise every executable site in the put and delete Core projections."""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from unittest.mock import patch

import edit_core
from get_allocation import name, require
from history_core import DELETE, PUT
from table_updates import INSERT, REMOVE
from undo_core import constructor


def exercise(program, item, locals_count, statements, calls, arms):
    functions = program["fns"]
    ids = {name(f): i for i, f in enumerate(functions)}
    fn = functions[ids[item]]
    clean = edit_core.projection(program, item)
    counts = Counter()

    def test(label, *, changed=False):
        counts[label] += 1
        case = f"{item} {label} #{counts[label]}"
        try:
            projected = edit_core.projection(program, item)
        except ValueError as exc:
            if changed or (label == "missing update" and str(exc) != "unexpected edit local flags"):
                raise
        else:
            require(changed, f"accepted malformed {case}")
            require(projected.split() != clean.split(), f"lost instruction change at {case}")

    def replace(label, record, key, value):
        old = record[key]
        require(old != value, f"ineffective {label} edit")
        record[key] = value
        try:
            test(label)
        finally:
            record[key] = old

    for slot in fn["locals"]:
        replace("ghost", slot, "ghost", not slot["ghost"])
        replace("mutable", slot, "mutable", not slot["mutable"])
        replace("type", slot, "ty", "Unit")

    def walk(rows):
        for i, row in enumerate(rows):
            kind, data = constructor(row["kind"])
            if kind == "Ghost":
                continue
            replace("unsupported", row, "kind", {"Unsupported": data})
            replace("disguised", row, "kind", {"Ghost": row["kind"]})

            # The update is the only mutable use of its table local.
            # Losing that call leaves an invalid mutable flag. Every other
            # omission must change the projected list of instructions.
            update = kind == "Call" and data["callee"]["Fn"] in (ids[INSERT], ids[REMOVE])
            rows.pop(i)
            try:
                test("missing update" if update else "omitted", changed=not update)
            finally:
                rows.insert(i, row)

            if kind == "Call":
                replace("ghost arguments", data, "ghost_args", [None])
                replace("callee", data, "callee", {"Fn": ids[PUT]})
                replace("destination", data, "dst", 0)
            elif kind == "Switch":
                for arm in data["arms"]:
                    replace("pattern", arm, "pattern", {"Int": "23"})
                    walk(arm["body"])

    walk(fn["body"])
    expected = {
        "ghost": locals_count, "mutable": locals_count, "type": locals_count,
        "unsupported": statements, "disguised": statements, "omitted": statements - 1,
        "missing update": 1, "ghost arguments": calls, "callee": calls, "destination": calls,
        "pattern": arms,
    }
    require(counts == expected, f"changed coverage for {item} edits: {counts}")
    require(edit_core.projection(program, item) == clean, f"failed to restore {item}")
    return clean, counts


def template_controls(program, put, delete):
    # Isolate substitution from the surrounding Lean declarations.
    def render(source):
        with patch.object(edit_core, "Path") as path:
            path.return_value.with_name.return_value.read_text.return_value = source
            return edit_core.render(program)

    markers = ("@put@", "@delete@", "@edits@")
    source = "\n".join(markers)
    expected = "\n".join((put, delete, edit_core.controls(program)))
    require(render(source) == expected, "incorrect edit template substitution")
    rejected = 0
    for marker in markers:
        for copies in (0, 2):
            try:
                render(source.replace(marker, marker * copies))
            except ValueError as exc:
                if str(exc) != f"missing or repeated edit site {marker}":
                    raise
                rejected += 1
            else:
                raise ValueError(f"accepted {copies} occurrences of {marker}")
    require(rejected == 6, "changed template control coverage")
    return rejected


def check(program):
    """Check one mutation per case, using only a private copy of Core."""
    candidate = deepcopy(program)
    put, p = exercise(candidate, PUT, locals_count=53, statements=68, calls=10, arms=14)
    delete, d = exercise(candidate, DELETE, locals_count=40, statements=49, calls=8, arms=10)
    counts = p + d
    counts["template"] = template_controls(candidate, put, delete)
    require(candidate == program, "a control changed the baseline program")
    total = sum(counts.values())
    return dict(cases=total, rejected=total - counts["omitted"], changed=counts["omitted"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, required=True)
    print(json.dumps(check(json.loads(parser.parse_args().core.read_bytes()))))
