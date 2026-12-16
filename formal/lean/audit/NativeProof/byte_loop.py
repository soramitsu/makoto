"""Replay the linked copy_bytes loop and its push_byte callee in Lean.

history_core checks the helper signatures, intrinsic specializations and
the enclosing executable declarations. Projection retains local indices,
ownership modes, predicates, loop arithmetic, early returns and cleanup.
"""
from copy import deepcopy
import json
from pathlib import Path

from get_allocation import name, require
from history_core import PUSH, COPY, check_bodies, statements
from linked_goals import prove_module
from undo_core import constructor, instruction_fields, number


def project(program):
    functions = program["fns"]

    def body(item):
        f, = (fn for fn in functions if name(fn) == item)
        return statements(f["body"])

    def place(p):
        i, path = instruction_fields(p, "local", "proj")
        require(path == [], "unexpected place projection")
        return number(i)

    def operand(o):
        kind, x = constructor(o)
        if kind in ("Move", "Copy"):
            return f"(.{kind.lower()} {number(x)})"
        require(kind == "Const", "unsupported byte-loop operand")
        if x == "Unit":
            return ".unit"
        value, = instruction_fields(x, "Int")
        ty, n = instruction_fields(value, "ty", "value")
        require(ty == "Usize" and n in ("0", "1", "2"), "unexpected byte-loop literal")
        return f"(.lit {n})"

    def call(data):
        dst, callee, args, ghosts = instruction_fields(data, "dst", "callee", "args", "ghost_args")
        fid, = instruction_fields(callee, "Fn")
        number(fid)
        require(fid < len(functions) and ghosts == 0, "unknown byte-loop call")
        f = functions[fid]
        if f["intrinsic"] == {"Heap": "VecNew"}:
            require(not args, "VecNew with arguments")
            return f"newVec {number(dst)}"
        target, arg = args
        p, = instruction_fields(target, "Mut")
        op, = instruction_fields(arg, "Value")
        inputs = f"{place(p)} {operand(op)}"
        if f["intrinsic"] == {"Heap": "VecTryReserve"}:
            return f"reserve {number(dst)} {inputs}"
        if f["intrinsic"] == {"Heap": "VecPush"}:
            require(dst is None, "VecPush destination")
            return f"appendByte {inputs}"
        require(name(f) == PUSH, "unrecognized copy helper")
        return f"invoke helper {number(dst)} {inputs}"

    def step(row):
        kind, data = constructor(row)
        if kind == "Call":
            return call(data)
        if kind == "Let":
            dst, rv = instruction_fields(data, "dst", "rv")
            i = number(dst)
            op, arg = constructor(rv)
            if op == "Use":
                return f"assign {i} {operand(arg)}"
            if op == "Len":
                return f"lengthOf {i} {place(arg)}"
            if op == "Unary":
                test, x = instruction_fields(arg, "op", "arg")
                require(test == "Not", "unknown unary operation")
                return f"negate {i} {operand(x)}"
            if op == "Binary":
                test, a, b = instruction_fields(arg, "op", "lhs", "rhs")
                operation = {"Lt": "less", "Add": "add"}[test]
                return f"{operation} {i} {operand(a)} {operand(b)}"
            if op == "Load":
                base, path = instruction_fields(arg, "local", "proj")
                projection, = path
                j, = instruction_fields(projection, "Index")
                return f"load {i} {number(base)} {number(j)}"
            if op == "Struct":
                require(arg["fields"] == [], "unexpected allocation error")
                return f"allocError {i}"
            require(op == "Variant", "unexpected byte-loop expression")
            tag, fields, ty = instruction_fields(arg, "index", "fields", "ty")
            x, = fields
            payload = program["types"][ty]["Enum"]["payloads"][0]
            code = "unitResult" if payload == ["Unit"] else "vecResult"
            return f"{code} {i} {number(tag)} {operand(x)}"
        if kind == "Assign":
            p, src = instruction_fields(data, "place", "src")
            return f"update {place(p)} {operand(src)}"
        if kind == "BoundsCheck":
            dst, index, base = instruction_fields(data, "dst", "index", "place")
            return f"bounds {number(dst)} {place(base)} {operand(index)}"
        if kind == "If":
            test, yes, no = instruction_fields(data, "cond", "then_block", "else_block")
            return f"branch {operand(test)} {block(yes)} {block(no)}"
        if kind == "Switch":
            x, arms = instruction_fields(data, "scrutinee", "arms")
            cases = []
            for arm in arms:
                p, stmts = instruction_fields(arm, "pattern", "body")
                binding, = instruction_fields(p, "Bind")
                tag, slots = instruction_fields(binding, "variant", "binds")
                slot, = slots
                cases.append(f"({number(tag)}, {number(slot)}, {block(stmts)})")
            return f"choose {operand(x)} [" + ", ".join(cases) + "]"
        if kind == "Drop":
            p, = instruction_fields(data, "place")
            return f"release {place(p)}"
        require(kind == "Return", "unknown byte-loop statement")
        x, = instruction_fields(data, "value")
        return f"exit {operand(x)}"

    def block(rows):
        return "[" + ",\n    ".join(map(step, rows)) + "]"

    def loop(rows):
        i, = (i for i, row in enumerate(rows) if "While" in row)
        head, test, iteration = instruction_fields(rows[i]["While"], "head", "cond", "body")
        # Scope ends at the back edge. The first temporary in this block
        # separates loop locals from the function locals kept across trips.
        first = min(row["Let"]["dst"] for row in head + iteration if "Let" in row)
        return ("⟨" + block(rows[:i]) + ",\n  " + block(head) + ", " + operand(test)
                + ", " + number(first) + ",\n  " + block(iteration) + ",\n  " + block(rows[i+1:]) + "⟩")

    return body(PUSH), body(COPY), block, loop


def controls(push, copy, block, loop):
    # Project the same way after mutating executable rows. The Lean
    # controls distinguish rejected programs from ordinary Err returns.
    extra = deepcopy(push)
    extra[0]["Call"]["args"][1]["Value"]["Const"]["Int"]["value"] = "2"
    unchecked = deepcopy(push)
    unchecked[3]["If"]["then_block"] = []
    for label, helper in (("extra", extra), ("unchecked", unchecked)):
        yield f"private def {label} := program {block(helper)}"

    for label in ("reversed", "stalled", "advanced", "leaked", "copied"):
        rows = deepcopy(copy)
        trip = rows[6]["While"]
        body = trip["body"]
        if label == "reversed":
            test = trip["head"][0]["Let"]["rv"]["Binary"]
            test["lhs"], test["rhs"] = test["rhs"], test["lhs"]
        elif label == "stalled":
            body[1]["Let"]["rv"]["Binary"]["rhs"]["Const"]["Int"]["value"] = "0"
        elif label == "advanced":
            body[3]["BoundsCheck"]["index"]["Copy"] = 6
        elif label == "leaked":
            del body[7]["Switch"]["arms"][1]["body"][1]
        else:
            rows[7]["Let"]["rv"]["Variant"]["fields"][0] = {"Copy": 2}
        yield f"private def {label} : Program :=\n  let helper := pushBody\n  {loop(rows)}"


def render(program):
    check_bodies(program)
    push, copy, block, loop = project(program)
    source = Path(__file__).with_name("ByteLoop.lean.inc").read_text(encoding="utf-8")
    parts = {"@push@": block(push), "@loop@": loop(copy),
             "@edits@": "\n\n".join(controls(push, copy, block, loop))}
    for marker in parts:
        require(source.count(marker) == 1, f"missing or duplicate ByteLoop marker {marker}")
    for marker, body in parts.items():
        source = source.replace(marker, body)
    return source


def check(work, env):
    program = json.loads((work / "core.json").read_bytes())
    prove_module(work, "ByteLoop", "", render(program), env)
    print("Replayed copy_bytes and push_byte with seven changed-program controls", flush=True)
