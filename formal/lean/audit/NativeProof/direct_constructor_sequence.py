"""Compare raw sequence reads and whole positive equality roots with signed direct traces.

The Lean reader is compared with the length rows computed here. Each comparison that
reads a length is also compared with the exact atom rows of the observed Rust graph.
"""
import argparse
import collections
import json
import os
from pathlib import Path
import subprocess
import tempfile

import direct_sequence

HERE = Path(__file__).resolve().parent


def source_checks(mutations):
    source = direct_sequence.fragments(direct_sequence.LOWER.read_text())
    baseline = direct_sequence.extract(source)
    if baseline != direct_sequence.OUTPUT.read_text():
        raise ValueError("sequence source lift is stale")
    if mutations:
        changes = [(a, b) for a, b, _ in direct_sequence.RULES]
        changes.extend([
            ('"Makoto.Seq.update"), [s, _, _]', '"Makoto.Seq.update"), [_, s, _]'),
            ('"Makoto.Seq.len"), [s]', '"Makoto.Seq.len"), [s, _]'),
            ('"Makoto.Seq.concat"), [s, t]', '"Makoto.Seq.concat"), [t, s]'),
        ])
        for old, new in changes:
            if source.count(old) != 1:
                raise ValueError(f"changed source no longer has a single {old!r}")
            try:
                changed = direct_sequence.extract(source.replace(old, new))
            except ValueError:
                continue
            if changed == baseline:
                raise ValueError(f"source mutation survived: {old}")
        print(f"{len(changes)} Rust rule mutations distinguished")


def logical_children(t):
    tag = t[0]
    if tag in ("Int", "Var", "True", "False", "BTrue", "BFalse"):
        return []
    if tag in ("Not", "Neg", "BNot"):
        return t[1:]
    if tag == "Infix":
        return t[2:]
    if tag == "Let":
        return t[3:]
    if tag == "ListLit":
        return []
    if tag == "App" and t[1][0] == "Const":
        name = t[1][1]
        if name in ("Makoto.Seq.update", "Makoto.Seq.push"):
            return t[2][:1]
        if name in ("Makoto.Seq.len", "Makoto.Seq.concat", "decide", "Makoto.toBool"):
            return t[2]
    raise ValueError(f"unexpected constructor visited inside a retained term: {tag}")


def tree(nodes, i):
    op, *args = nodes[i]
    if op == "constant":
        return [op, args[0]]
    if op == "atom":
        return [op, [int(x) for x in args[0]]]
    if op == "and":
        return [op, *(tree(nodes, x) for x in args)]
    raise ValueError(f"unexpected equality root: {op}")


LENGTH = ["App", ["Const", "Makoto.Seq.len"]]


def units(goal, graph):
    """Give each projected binder its carrier and unit row over the observed columns."""
    width = len(graph["columns"])
    rows = {}
    for column, position in enumerate(graph["columns"]):
        b, k = goal["binders"][position]
        rows[b[0]] = (k, [0] + [int(i == column) for i in range(width)])
    return width, rows


def operands(goal, graph):
    """Return the affine length row of each retained sequence operand."""
    binders = {b[0]: k for b, k in goal["binders"]}
    width, rows = units(goal, graph)
    basis = {i: row for i, (k, row) in rows.items() if k[0] == "List"}

    def operand(t):
        if t[0] == "Var" and binders[t[1]][0] == "List":
            return binders[t[1]][1], basis[t[1]], [t[1]]
        if t[0] == "ListLit":
            return t[1], [len(t[2])] + [0] * width, []
        if t[0] != "App" or t[1][0] != "Const":
            return None
        name = t[1][1]
        if name not in ("Makoto.Seq.update", "Makoto.Seq.push", "Makoto.Seq.concat"):
            return None
        k, row, ids = operand(t[2][0])
        if name == "Makoto.Seq.push":
            row = [row[0]+1, *row[1:]]
        if name == "Makoto.Seq.concat":
            right, other, more_ids = operand(t[2][1])
            if right != k:
                raise ValueError("concat element carriers differ")
            row = [a+b for a, b in zip(row, other, strict=True)]
            ids = ids + more_ids
        return k, row, ids

    return width, basis, operand


def roots(goal, graph):
    """Pair each retained premise and the claim with its observed root."""
    n = sum(graph["included"])
    kept = [t for t, ok in zip(goal["premises"], graph["included"], strict=True) if ok]
    return [*zip(kept, reversed(graph["roots"][:n]), strict=True), (goal["claim"], graph["roots"][-1])]


def reads(t):
    """Count the length reads that `cases` visits in one term."""
    return (t[:2] == LENGTH) + sum(reads(child) for child in logical_children(t))


def atom_rows(goal, trace, adjust=None):
    """Compare comparisons that read a length with the exact atom rows of the Rust graph.

    The graph stores an atom `r` as `r · (1, columns) ≥ 0`. `a ≤ b` is the atom
    `b - a`; `a < b` negates the atom `a - b`; an integer equality conjoins both.
    Every root with a length read must have the same nonconstant signed atom rows as
    its source comparisons. Rows over Boolean columns are allowed only when the root
    also contains a Boolean equality. Returns the length reads compared and those in
    roots that Rust folded to a constant. `adjust` changes each length row for controls.
    """
    graph = trace["graph"]
    width, _, operand = operands(goal, graph)
    _, unit = units(goal, graph)
    flags = {c for c, p in enumerate(graph["columns"]) if goal["binders"][p][1][0] == "Bool"}

    def linear(t):
        if t[0] == "Int":
            return [int(t[1])] + [0] * width
        if t[0] == "Var" and t[1] in unit and unit[t[1]][0] == ["Int"]:
            return list(unit[t[1]][1])
        if t[0] == "Neg":
            return [-x for x in linear(t[1])]
        if t[0] == "Infix" and t[1] in ("Add", "Sub"):
            sign = 1 if t[1] == "Add" else -1
            return [a + sign*b for a, b in zip(linear(t[2]), linear(t[3]), strict=True)]
        if t[0] == "Infix" and t[1] == "Mul":
            a, b = linear(t[2]), linear(t[3])
            if not any(a[1:]):
                return [a[0]*x for x in b]
            if not any(b[1:]):
                return [b[0]*x for x in a]
        if t[:2] == LENGTH:
            row = operand(t[2][0])[1]
            return adjust(row) if adjust else row
        raise ValueError(f"unsupported integer term beside a length read: {t[0]}")

    def flag(t):
        return t[0] in ("BTrue", "BFalse") or (
            t[0] == "Var" and t[1] in unit and unit[t[1]][0] == ["Bool"])

    def source(t, out):
        if t[0] in ("True", "False"):
            return False
        if t[0] == "Not":
            return source(t[1], out)
        if t[0] == "Infix" and t[1] in ("And", "Or", "Imp", "Iff"):
            return source(t[2], out) | source(t[3], out)
        if t[0] == "Infix" and t[1] in ("Eq", "Ne") and flag(t[2]) and flag(t[3]):
            return True
        if t[0] == "Infix" and t[1] in ("Le", "Lt", "Ge", "Gt", "Eq", "Ne"):
            up = [b - a for a, b in zip(linear(t[2]), linear(t[3]), strict=True)]
            down = [-x for x in up]
            for row in {"Le": [up], "Gt": [up], "Ge": [down], "Lt": [down]}.get(t[1], [up, down]):
                if any(row[1:]):
                    out.add(tuple(row))
            return False
        raise ValueError(f"unsupported connective beside a length read: {t[0]} {t[1] if t[0] == 'Infix' else ''}")

    def observed(i, out, seen):
        if i in seen:
            return
        seen.add(i)
        op, *args = graph["nodes"][i]
        if op == "atom":
            row = tuple(int(x) for x in args[0])
            if any(row[1:]):
                out.add(row)
        elif op != "constant":
            for j in args:
                observed(j, out, seen)

    compared = folded = 0
    for t, (i, _) in roots(goal, graph):
        count = reads(t)
        if not count:
            continue
        if graph["nodes"][i][0] == "constant":
            folded += count
            continue
        expected, actual = set(), set()
        boolean = source(t, expected)
        observed(i, actual, set())
        extra = {r for r in actual - expected
                 if not boolean or any(x and j - 1 not in flags for j, x in enumerate(r) if j)}
        if not expected <= actual or extra:
            raise ValueError(f"length comparison rows differ from the Rust atoms in {goal['id']}")
        compared += count
    return compared, folded


def cases(goal, trace):
    graph = trace["graph"]
    if trace["id"] != goal["id"] or trace["evidence"] != goal["evidence"]:
        raise ValueError("trace identity mismatch")
    if graph["included"] != goal["supportedPremises"] or graph["columns"] != goal["columns"]:
        raise ValueError("trace columns or retained premises differ from inventory")
    width, basis, operand = operands(goal, graph)

    n = sum(graph["included"])
    length_facts = []
    for i, positive in graph["roots"][n:-1]:
        if not positive:
            raise ValueError("negative length fact")
        length_facts.append(tree(graph["nodes"], i))

    def lengths(t):
        if t[:2] == ["App", ["Const", "Makoto.Seq.len"]]:
            k, row, ids = operand(t[2][0])
            if any(["atom", basis[i]] not in length_facts for i in ids):
                raise ValueError("missing observed nonnegative list-length root")
            yield ["len", t, k, goal["binders"], graph["columns"], row]
        for child in logical_children(t):
            yield from lengths(child)

    yield from lengths(goal["claim"])
    kept = [t for t, ok in zip(goal["premises"], graph["included"], strict=True) if ok]
    for t, (i, pos) in zip(kept, reversed(graph["roots"][:n]), strict=True):
        if not pos:
            raise ValueError("negative premise root")
        if t[:2] == ["Infix", "Eq"]:
            left, right = operand(t[2]), operand(t[3])
            if left and right:
                if left[0] != right[0]:
                    raise ValueError("different sequence equality carriers")
                yield ["eq", t, left[0], goal["binders"], graph["columns"], tree(graph["nodes"], i)]
        yield from lengths(t)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", type=Path)
    parser.add_argument("--graphs", type=Path)
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    source_checks(args.mutations)
    if bool(args.inventory) != bool(args.graphs):
        parser.error("supply both --inventory and --graphs")
    if not args.inventory:
        return
    counts = collections.Counter()
    controls = {
        "constant": lambda row: [row[0] + 1, *row[1:]],
        "coefficient": lambda row: [row[0], *(2*x for x in row[1:])],
    }
    rejected = collections.Counter()
    with tempfile.TemporaryDirectory(prefix="makoto-sequence-syntax-") as directory:
        directory = Path(directory)
        path = directory/"cases.jsonl"
        with path.open("w") as out, args.graphs.open() as traces:
            for g, line in zip(json.loads(args.inventory.read_bytes()), traces, strict=True):
                trace = json.loads(line)
                for case in cases(g, trace):
                    counts[case[0]] += 1
                    out.write(json.dumps(case, separators=(",",":"))+"\n")
                compared, folded = atom_rows(g, trace)
                counts["atom"] += compared
                counts["folded"] += folded
                if args.mutations and compared:
                    for name, change in controls.items():
                        try:
                            atom_rows(g, trace, change)
                        except ValueError:
                            rejected[name] += 1
        if not (counts["len"] and counts["eq"]):
            raise ValueError("missing length or equality case")
        if counts["atom"] + counts["folded"] != counts["len"]:
            raise ValueError("a length read was not compared with the Rust atoms")
        if args.mutations and not all(rejected[name] for name in controls):
            raise ValueError("a changed length row matched the Rust atoms")
        driver = directory/"DirectSequenceComparison.lean"
        driver.write_bytes((HERE/"direct_constructor_sequence.lean.in").read_bytes())
        cmd = ["lean", "-DwarningAsError=true", "--run", str(driver), str(path)]
        subprocess.run(cmd, check=True, cwd=HERE.parents[1], env=os.environ)
        if args.mutations:
            changed = json.loads(path.read_text().splitlines()[0])
            changed[-1] = ["foreign-result"]
            path.write_text(json.dumps(changed)+"\n")
            check = subprocess.run(cmd, cwd=HERE.parents[1], capture_output=True, text=True)
            if check.returncode == 0 or "result mismatch" not in check.stderr:
                raise ValueError("changed observation was not rejected by the comparison")
        print(f"{counts['len']} raw length reads and {counts['eq']} whole sequence equality roots matched")
        print(f"{counts['atom']} length reads matched the exact Rust atom rows of their comparisons; "
              f"{counts['folded']} are in roots Rust folded to a constant")
        if args.mutations:
            print(f"changed length rows rejected in {rejected['constant']} goals (constant + 1) "
                  f"and {rejected['coefficient']} goals (coefficients doubled)")


if __name__ == "__main__":
    main()
