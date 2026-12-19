#!/usr/bin/env python3
"""Bind the adaptive fast-row equations to the exact released Makoto Core.

Interpret both outcomes of each conditional, including short circuiting,
early returns, private helper calls, checked arithmetic and the mutable
record. Check all input rows, both selector decisions and every live
accumulator with one addition of headroom. The independent caller still
has to establish that headroom and select the actual row.
"""
import argparse
import copy
import json
from pathlib import Path

import z3 as z

if __package__:
    from . import adaptive_lrat, adaptive_proof as spec, adaptive_verify as verify
else:
    import adaptive_lrat
    import adaptive_proof as spec
    import adaptive_verify as verify

require, bv = spec.require, spec.bv
FUNCTIONS = {16: "add_room", 18: "valid_payment", 19: "valid_maintenance",
             20: "record_mixed", 21: "record_room"}


def single(node):
    require(len(node) == 1, "ambiguous Core tag")
    return next(iter(node.items()))


def operand(env, node):
    tag, x = single(node)
    if tag == "Copy":
        return env[x]
    require(tag == "Const", "unsupported operand")
    kind, value = single(x)
    if kind == "Bool":
        return z.BoolVal(value)
    require(kind == "Int", "unsupported constant")
    width = {"U8": 8, "U64": 64}[value["ty"]]
    n = int(value["value"])
    require(0 <= n < 2**width, "integer range")
    return bv(n, width)


def merge(cond, yes, no):
    if isinstance(yes, tuple):
        return tuple(merge(cond, x, y) for x, y in zip(yes, no, strict=True))
    return yes if z.eq(yes, no) else z.If(cond, yes, no)


def field(place):
    require(place["local"] == 0 and len(place["proj"]) == 1, "unsupported projection")
    return place["proj"][0]["Field"]


def expression(env, node, active, checks):
    tag, op = single(node)
    if tag == "Use":
        return operand(env, op)
    if tag == "Load":
        return env[0][field(op)]
    if tag == "Struct":
        require(op["ty"] == 0 and len(op["fields"]) == 2, "not Wide")
        return tuple(operand(env, arg) for arg in op["fields"])
    if tag == "Unary" and op["op"] == "Not":
        return z.Not(operand(env, op["arg"]))
    if tag == "Cast":
        x = operand(env, op["arg"])
        require(x.size() == 8 and op["to"] == "U64" and not op["wrapping"], "unexpected cast")
        return spec.extend(x)
    require(tag == "Binary", "unsupported expression " + tag)
    a, b = (operand(env, op[k]) for k in ("lhs", "rhs"))
    name = op["op"]
    if name in ("Div", "Rem"):
        divisor = b.as_long()
        require(divisor in (2, 4, 8), "unexpected flag divisor")
        return z.LShR(a, divisor.bit_length()-1) if name == "Div" else a & (divisor-1)
    if name == "Sub":
        checks.append(z.Implies(active, z.UGE(a, b)))
        return a-b
    if name == "Add":
        checks.append(z.Implies(active, z.UGE(a+b, a)))
        return a+b
    if name == "AddWrap":
        return a+b
    if name in ("Eq", "Ne"):
        return a == b if name == "Eq" else a != b
    return {"Lt": z.ULT, "Le": z.ULE, "Gt": z.UGT}[name](a, b)


def call(program, fid, args, active, checks, visited):
    fn = program[fid]
    require(fn["name"] == {"module": "reconciliation", "name": FUNCTIONS[fid]}, "wrong callee")
    require(fn["params"] == [{"local": j, "mode": "RefMut" if j == 0 and fid >= 20 else "Value"}
                             for j in range(len(args))], "argument order")
    exits = []

    def block(env, body, guard):
        for item in body:
            tag, step = single(item["kind"])
            if tag == "Ghost":
                continue
            visited.add((fid, item["site"]))
            if tag == "Return":
                exits.append((guard, (operand(env, step["value"]), env[0])))
                return None
            if tag == "If":
                test = operand(env, step["cond"])
                yes = block(env.copy(), step["then_block"], z.And(guard, test))
                no = block(env.copy(), step["else_block"], z.And(guard, z.Not(test)))
                if yes is None and no is None:
                    return None
                if yes is None or no is None:
                    env, guard = no if yes is None else yes
                else:
                    env = {j: merge(test, yes[0][j], no[0][j]) for j in yes[0].keys() & no[0].keys()}
                    guard = z.Or(yes[1], no[1])
            elif tag == "Let":
                env[step["dst"]] = expression(env, step["rv"], guard, checks)
            elif tag == "Assign":
                require(fid >= 20, "write in a pure helper")
                ledger = list(env[0])
                ledger[field(step["place"])] = operand(env, step["src"])
                env[0] = tuple(ledger)
            elif tag == "Call":
                callee = step["callee"]["Fn"]
                require(callee in FUNCTIONS and callee < fid and not step["ghost_args"],
                        "unsupported callee")
                params = step["args"]
                values = []
                if callee == 20:
                    require(params[0] == {"Mut": {"local": 0, "proj": []}}, "changed borrow")
                    values.append(env[0])
                    params = params[1:]
                values.extend(operand(env, arg["Value"]) for arg in params)
                result, updated = call(program, callee, values, guard, checks, visited)
                if callee == 20:
                    env[0] = updated
                env[step["dst"]] = result
            else:
                raise ValueError("unsupported statement " + tag)
        return env, guard

    require(block(dict(enumerate(args)), fn["body"], active) is None, "row fell through")
    checks.append(z.Implies(active, z.Or(*[g for g, _ in exits])))
    result = exits[-1][1]
    for guard, value in reversed(exits[:-1]):
        result = merge(guard, value, result)
    return result


def sites(body):
    for item in body:
        kind, step = single(item["kind"])
        if kind != "Ghost":
            yield item["site"], item["kind"]
        if kind == "If":
            yield from sites(step["then_block"])
            yield from sites(step["else_block"])


def obligation(program):
    d = spec.D
    totals = (d[0], tuple(d[1:3]), tuple(d[3:5]), tuple(d[5:7]), d[7], tuple(d[8:10]), tuple(d[10:]))
    args = [totals, *spec.ROW, z.BitVec("remaining", 64), z.Bool("use_mixed")]
    checks, visited = [], set()
    rc, out = call(program, 21, args, z.BoolVal(True), checks, visited)
    expected = [(i, j) for i in FUNCTIONS for j, _ in sites(program[i]["body"])]
    require(len(expected) == len(visited) and set(expected) == visited, "untranslated statement")
    actual = [out[0], *out[1], *out[2], *out[3], out[4], *out[5], *out[6]]
    code, next_d = spec.row_step(d, False)
    checks.append(rc == spec.low(code, 8))
    checks.extend(x == z.If(code == 0, y, old)
                  for x, y, old in zip(actual, next_d, d, strict=True))
    # DeltaRow.checked needs these same five strict one-word bounds.
    room = z.And(*[d[j] != bv(-1) for j in (3, 5, 7, 8, 10)])
    return z.And(room, z.Not(z.And(*checks))), visited


def controls(program, name):
    """The same concrete arguments must pass before the edit and fail after it."""
    accepted, _ = obligation(program)
    rejected = []
    priority = {"valid-first": 61, "adaptive": 98, "payment-first": 64, "residual": 64, "leading": 64, "collected": 64}
    edits = [
        ("checked low addition", 16, 6, False, (0, 1, 0, 1, 0, 0, 0, 4)),
        ("payment predicate", 18, 41, True, (1, 0, 0, 0, 0, 0, 0, 11)),
        ("maintenance predicate", 19, 23, True, (0, 0, 0, 0, 0, 0, 0, 0)),
        ("mixed priority", 20, 2, True, (2, 0, 1, 0, 0, 0, 0, 0)),
        ("regular priority", 21, priority[name], False, (2, 0, 0, 0, 0, 0, 0, 0)),
    ]
    if name in ("residual", "leading", "collected"):
        edits.append(("add paid to maintenance", 20, 30, True, (1, 7, 7, 0, 1, 1, 7, 11)))
    for label, fid, pc, mixed, row in edits:
        edited = copy.deepcopy(program)
        node = dict(sites(edited[fid]["body"]))[pc]
        if fid == 16 or (fid, pc) == (20, 30):
            node["Let"]["rv"]["Binary"]["op"] = "Add"
        elif fid in (18, 19):
            node["Return"]["value"] = {"Const": {"Bool": True}}
        else:
            node["Return"]["value"]["Const"]["Int"]["value"] = "3"
        changed, _ = obligation(edited)
        bindings = [(x, bv(-1 if i == 6 else 0)) for i, x in enumerate(spec.D)]
        bindings.extend((x, bv(v, x.size())) for x, v in zip(spec.ROW, row, strict=True))
        bindings.extend([(z.Bool("use_mixed"), z.BoolVal(mixed)), (z.BitVec("remaining", 64), bv(1))])
        require(z.is_false(z.simplify(z.substitute(accepted, *bindings))) and
                z.is_true(z.simplify(z.substitute(changed, *bindings))), "control failed: " + label)
        rejected.append(label)
    return rejected


def audit(machine, evidence, solver=None, mutations=False, names=verify.BUILDS):
    reports = {}
    for name in names:
        root = machine / name
        release = verify.release(root, name)
        raw = (root / "package/target/release" / verify.source.PACKAGE).read_bytes()
        core = verify.source.digest("core", raw)
        require(verify.source.digest("artifact", raw) == release["artifact"], "unbound Core")
        program = json.loads(raw)["fns"]
        bad, visited = obligation(program)
        hashes = adaptive_lrat.certify(bad, evidence / name, solver, replay=solver is None)
        reports[name] = {"core": core, "ofuda": release["ofuda"], "formula_and_proof": hashes,
                         "statements": {v: sum(i == j for i, _ in visited) for j, v in FUNCTIONS.items()}}
        if mutations:
            reports[name]["rejected"] = controls(program, name)
    require({f.name for f in evidence.iterdir()} == set(reports), "unexpected Core evidence")
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--machine", type=Path, required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--produce", type=Path)
    mode.add_argument("--replay", type=Path)
    parser.add_argument("--cadical", type=Path)
    parser.add_argument("--mutations", action="store_true")
    variant = parser.add_mutually_exclusive_group()
    variant.add_argument("--payment-first", action="store_const", dest="name", const="payment-first")
    variant.add_argument("--residual", action="store_const", dest="name", const="residual")
    variant.add_argument("--leading", action="store_const", dest="name", const="leading")
    variant.add_argument("--collected", action="store_const", dest="name", const="collected")
    args = parser.parse_args()
    if bool(args.produce) != bool(args.cadical):
        parser.error("--cadical required only for production")
    if args.produce:
        args.produce.mkdir()
    names = (args.name,) if args.name else verify.BUILDS
    result = audit(args.machine, args.produce or args.replay, args.cadical, args.mutations, names)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
