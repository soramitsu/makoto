"""Check all seven projected HashMap mutations against isolated changes.

Raw omissions must fail the linked Core inventory. The instruction emitters
are exercised separately on the already decoded blocks. There, omitting
a statement must change the Lean instructions even without the inventory.
"""
import argparse
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
from unittest.mock import patch

import append_core
import mutation_core
import selected_core
from get_allocation import name, require
from receipt_identity import canonical
from table_updates import APPEND, ERASE, INSERT, PUSH, REMOVE, REPLACE, SET, check_bodies
from undo_core import constructor

# Number of locals, executable statements, calls and erased lemma calls.
COVERAGE = {
    INSERT: (23, 25, 4, 5),
    REMOVE: (16, 17, 5, 4),
    PUSH: (8, 11, 2, 0),
    APPEND: (7, 5, 1, 10),
    SET: (6, 3, 1, 1),
    REPLACE: (8, 4, 1, 5),
    ERASE: (6, 3, 1, 1),
}


def projections(program):
    methods, code = mutation_core.project(program)
    for item in (INSERT, REMOVE):
        yield item, mutation_core, methods[item], code

    helper, wrapper, emit, invoke = append_core.project(program)
    yield PUSH, append_core, helper, emit
    yield APPEND, append_core, wrapper, invoke

    methods, code = selected_core.project(program)
    for item, label in ((SET, "set"), (REPLACE, "replace"), (ERASE, "erase")):
        index, rows = methods[label]
        yield item, selected_core, rows, lambda body, i=index: code(i, body)


def sites(rows, *, raw):
    for i, row in enumerate(rows):
        kind, data = constructor(row["kind"] if raw else row)
        yield rows, i, kind, data
        if kind == "Switch":
            for arm in data["arms"]:
                yield from sites(arm["body"], raw=raw)
        elif kind == "If":
            yield from sites(data["then_block"], raw=raw)
            yield from sites(data["else_block"], raw=raw)


def rejected(case, action, *args, reason=None):
    try:
        action(*args)
    except ValueError as error:
        if reason is not None and str(error) != reason:
            raise
        return
    raise ValueError(f"accepted {case}")


def exercise(program, item, module, rows, emit):
    fn, = (f for f in program["fns"] if name(f) == item)
    clean = emit(rows)
    counts = Counter()

    def change(case, obj, field, value):
        original = obj[field]
        require(canonical(original) != canonical(value), f"ineffective {case} control in {item}")
        obj[field] = value
        try:
            rejected(f"{case} in {item}", module.project, program)
        finally:
            obj[field] = original
        counts[case] += 1

    for slot in fn["locals"]:
        change("type", slot, "ty", "Unit")
        for flag in ("mutable", "ghost"):
            change(flag, slot, flag, not slot[flag])
    # Python equality would accept false for 0 and true for 1.
    for param in fn["params"][:2]:
        change("boolean index", param, "local", bool(param["local"]))

    for block, index, kind, data in sites(fn["body"], raw=True):
        if kind == "Ghost":
            change("erased statement", block[index], "kind", {"Ghost": {"Unsupported": data}})
            continue
        if kind == "Call":
            # A dictionary with the expected length is still malformed.
            change("ghost arguments", data, "ghost_args", {str(i): None for i in range(len(data["ghost_args"]))})
        row = block.pop(index)
        try:
            rejected(f"missing {kind} in {item}", check_bodies, program, reason=f"changed update body in {item}")
        finally:
            block.insert(index, row)
        counts["raw omission"] += 1

    for block, index, kind, data in sites(rows, raw=False):
        row = block.pop(index)
        try:
            require(emit(rows).split() != clean.split(), f"unobserved {kind} omission in {item}")
            counts["changed"] += 1
        finally:
            block.insert(index, row)
        block[index] = {"Unsupported": data}
        try:
            rejected(f"unsupported {kind} in {item}", emit, rows)
            counts["unsupported"] += 1
        finally:
            block[index] = row
    require(emit(rows) == clean, f"failed to restore {item}")

    locals_, statements, calls, ghosts = COVERAGE[item]
    expected = {"type": locals_, "mutable": locals_, "ghost": locals_, "boolean index": 2,
                "ghost arguments": calls, "erased statement": ghosts, "raw omission": statements,
                "unsupported": statements, "changed": statements}
    require(counts == Counter(expected), f"changed control coverage in {item}: {counts}")
    return counts


def templates(program, module, markers, message):
    # Replace only the template reader. Keep the projection, control
    # variants and substitution checks identical to the normal renderer.
    source = "\n".join(markers)
    with patch.object(module, "Path") as path:
        reader = path.return_value.with_name.return_value.read_text
        reader.return_value = source
        baseline = module.render(program)
        require(all(marker not in baseline for marker in markers), "unfilled projection marker")
        for marker in markers:
            for copies in (0, 2):
                reader.return_value = source.replace(marker, marker * copies)
                rejected(f"{copies} copies of {marker}", module.render, program, reason=message + marker)
    return 2 * len(markers)


def check(program):
    candidate = deepcopy(program)
    counts = Counter()
    seen = set()
    for item, module, rows, emit in projections(candidate):
        require(item not in seen, f"repeated mutation projector {item}")
        seen.add(item)
        counts.update(exercise(candidate, item, module, rows, emit))
    require(seen == set(COVERAGE), "incomplete table projection controls")

    for module, labels, message in [
        (mutation_core, "insert remove controls", "missing or repeated mutation site "),
        (append_core, "helper selected controls", "missing or repeated append site "),
        (selected_core, "set replace erase copyInput useMoved noBounds first copyPair eraseFirst",
         "expected one selected marker "),
    ]:
        counts["template"] += templates(candidate, module, [f"@{label}@" for label in labels.split()], message)
    require(counts["template"] == 30, "changed table template coverage")
    require(canonical(candidate) == canonical(program), "a control modified the baseline")
    total = sum(counts.values())
    return dict(cases=total, rejected=total - counts["changed"], changed=counts["changed"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, required=True)
    print(json.dumps(check(json.loads(parser.parse_args().core.read_bytes()))))
