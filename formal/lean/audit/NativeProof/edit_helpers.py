"""Translate the checked next_depth and push_node instructions used by both writes."""
from copy import deepcopy
import json
from pathlib import Path

from get_allocation import name, require
from history_core import DEPTH, LINK, check_bodies, statements
from linked_goals import prove_module
from undo_core import constructor, instruction_fields, number


def code(steps):
    return "  [" + ",\n   ".join(steps) + "]"


def depth_code(body):
    def operand(op):
        kind, item = constructor(op)
        if kind == "Copy":
            return f"(copy {number(item)})"
        require(kind == "Const", "expected a depth operand")
        value, = instruction_fields(item, "Int")
        ty, x = instruction_fields(value, "ty", "value")
        require(ty == "U64" and type(x) is str and x.isascii() and x.isdecimal()
                and 0 <= int(x) < 2**64 and str(int(x)) == x, "invalid depth constant")
        return f"(literal {x})"

    ref = dict(local=0, proj=[])
    field = dict(local=0, proj=[{"Variant": 1}, {"Field": 0}, "Deref", {"Field": 3}])

    def expr(rv):
        kind, x = constructor(rv)
        if kind == "Use":
            return operand(x)
        if kind == "Tag":
            require(x == ref, "wrong history argument")
            return "tag"
        if kind == "Load":
            require(x == field, "unexpected depth load")
            return "load"
        if kind == "Binary":
            op, lhs, rhs = instruction_fields(x, "op", "lhs", "rhs")
            fn = {"Eq": "equal", "Add": "add"}[op]
            return f"({fn} {operand(lhs)} {operand(rhs)})"
        if kind == "Struct":
            require(x["fields"] == [], "expected the checked empty AllocError")
            return "allocError"
        require(kind == "Variant", "unknown depth expression")
        index, fields, _ = instruction_fields(x, "index", "fields", "ty")
        arg, = fields
        return f"(variant {number(index)} {operand(arg)})"

    def step(stmt):
        kind, x = constructor(stmt)
        if kind == "Let":
            dst, rv = instruction_fields(x, "dst", "rv")
            return f"bind {number(dst)} {expr(rv)}"
        if kind == "VariantCheck":
            require(x["place"] == ref, "wrong variant argument")
            return "check " + number(x["variant"])
        if kind == "Switch":
            scrutinee, arms = instruction_fields(x, "scrutinee", "arms")
            head, rest = arms
            require(head["pattern"] == {"Int": "1"} and rest["pattern"] == "Wildcard",
                    "expected the present arm followed by the default")
            op = f"(equal {operand(scrutinee)} (literal 1))"
            yes, no = head["body"], rest["body"]
        elif kind == "If":
            cond, yes, no = instruction_fields(x, "cond", "then_block", "else_block")
            op = operand(cond)
        else:
            require(kind == "Return", "unknown depth statement")
            return "exit " + operand(x["value"])
        return f"branch {op}\n{depth_code(yes)}\n{depth_code(no)}"

    return code(map(step, body))


def link_code(body, swap):
    def operand(op):
        mode, i = constructor(op)
        require(mode in ("Move", "Copy"), "unknown box operand")
        return f"(.{mode.lower()} {number(i)})"

    history = dict(local=0, proj=[{"Field": 1}])

    def step(stmt):
        kind, x = constructor(stmt)
        if kind == "Let":
            dst, rv = instruction_fields(x, "dst", "rv")
            out = number(dst)
            if rv == "None":
                return f"emptyStack {out}"
            tag, op = constructor(rv)
            if tag == "Use":
                return f"assign (.reg {out}) {operand(op)}"
            require(tag == "Some", "wrong box constructor")
            return f"someBox {out} {operand(op)}"
        if kind == "Call":
            dst, fn, args, ghosts = instruction_fields(x, "dst", "callee", "args", "ghost_args")
            dest, arg = args
            op, = instruction_fields(arg, "Value")
            require(fn == {"Fn": swap} and dest == {"Mut": history} and ghosts == 0,
                    "expected the checked history swap")
            return f"replace {number(dst)} (.field 0 1) {operand(op)}"
        if kind in ("Drop", "Assign"):
            p = x["place"]
            if p == history:
                return "release (.field 0 1)" if kind == "Drop" else "assign (.field 0 1) " + operand(x["src"])
            require(p["proj"] == ["Deref", {"Field": 2}], "wrong box field")
            i = number(p["local"])
            return f"dropRest {i}" if kind == "Drop" else f"setRest {i} " + operand(x["src"])
        require(kind == "Return" and x == {"value": None}, "expected a unit return")
        return "finish"

    return code(map(step, body))


def render(program):
    # This complete comparison binds all local types, nominal type IDs,
    # signatures, field indices and operand modes before projection.
    check_bodies(program)

    def body(item):
        fn, = (f for f in program["fns"] if name(f) == item)
        return statements(fn["body"])

    depth, link = body(DEPTH), body(LINK)
    swap = link[2]["Call"]["callee"]["Fn"]
    early, overflow = deepcopy(depth), deepcopy(depth)
    top = early[1]["Switch"]["arms"][0]["body"]
    top[2]["Let"]["rv"]["Binary"]["rhs"]["Const"]["Int"]["value"] = str(2**64 - 2)
    cond = overflow[1]["Switch"]["arms"][0]["body"][3]["If"]
    cond["then_block"], cond["else_block"] = cond["else_block"], cond["then_block"]
    lost, duplicate = deepcopy(link), deepcopy(link)
    del lost[5]
    duplicate[6]["Let"]["rv"]["Some"] = {"Copy": 2}
    template = Path(__file__).with_name("EditHelpers.lean.inc").read_text(encoding="utf-8")
    for marker, source in [("depth", depth_code(depth)), ("early", depth_code(early)),
                           ("overflow", depth_code(overflow)), ("link", link_code(link, swap)),
                           ("lost", link_code(lost, swap)), ("duplicate", link_code(duplicate, swap))]:
        site = f"@{marker}@"
        require(template.count(site) == 1, f"expected a single {site}")
        template = template.replace(site, source)
    return template


def check(work, env):
    prove_module(work, "EditHelpers", "", render(json.loads((work / "core.json").read_bytes())), env)
    print("Projected next_depth and push_node, including four changed paths.", flush=True)
