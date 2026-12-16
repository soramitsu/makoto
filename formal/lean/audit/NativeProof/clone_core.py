"""Project the two owned String constructors from validated linked Core.

Both bodies borrow only the input bytes. Check the exact argument or
field that supplies this loan, then keep local numbers, moves, copy
modes, conditionals and both ownership paths in the generated program.
"""
from copy import deepcopy
import json
from pathlib import Path

from get_allocation import INDEX, KEY, U8, VALUE, name, original, require
from history_core import CLONE, statements
from linked_goals import prove_module
from receipt_identity import canonical
from undo_core import constructor, instruction_fields, number


def projection(program, item):
    reads = original(program)
    functions, types = program["fns"], program["types"]
    vector, view = {"Vec": U8}, {"Slice": U8}
    key = reads[VALUE]["locals"][1]["ty"]
    result = reads[KEY]["ret"]
    error = types[result["Enum"]]["Enum"]["payloads"][1][0]
    record = types[key["Struct"]]["Struct"]
    require(name(record) == "string::String" and record["copy"] is False
            and record["fields"] == [dict(name="storage", ty=vector)]
            and types[error["Struct"]]["Struct"]["copy"] is True, "unexpected String or error layout")

    def signature(f, params, ret, effects):
        actual = (f["params"], [slot["ty"] for slot in f["locals"][:len(params)]], f["ret"], f["effects"])
        expected = ([dict(local=i, mode=mode) for i, (mode, _) in enumerate(params)],
                    [ty for _, ty in params], ret, effects)
        require(canonical(actual) == canonical(expected), f"changed signature in {name(f)}")

    source, path = (key, [{"Field": 0}]) if item == CLONE else (view, [])
    fn, = (f for f in functions if name(f) == item)
    signature(fn, [("Ref", source)], result, ["Alloc"])
    local_types = [source, vector, vector, INDEX, "Bool", "Bool", "Bool", error, result, key, result]
    slots = [(slot["ty"], slot["mutable"], slot["ghost"]) for slot in fn["locals"]]
    require(fn["intrinsic"] is None and fn["body"]
            and canonical(slots) == canonical([(ty, i == 2, False) for i, ty in enumerate(local_types)]),
            f"changed String locals in {item}")

    def local(i):
        out = number(i)
        require(i < len(slots), "unknown String local")
        return out

    def loan(p):
        require(canonical(p) == canonical(dict(local=0, proj=path)), "wrong borrowed byte source")

    def target(p):
        base, proj = instruction_fields(p, "local", "proj")
        require(proj == [], "expected a local vector")
        return local(base)

    def operand(op):
        kind, arg = constructor(op)
        if kind == "Const":
            require(arg == {"Int": {"ty": "Usize", "value": "0"}}, "unexpected constant")
            return ".zero"
        require(kind in ("Move", "Copy"), "unsupported String operand")
        return f"(.{kind.lower()} {local(arg)})"

    def call(data):
        dst, callee, args, ghosts = instruction_fields(data, "dst", "callee", "args", "ghost_args")
        i, = instruction_fields(callee, "Fn")
        number(i)
        require(i < len(functions) and ghosts == 0, "unknown String call")
        f = functions[i]
        op, = instruction_fields(f["intrinsic"], "Heap")
        require(f["body"] is None, "unexpected heap body")
        if op == "VecNew":
            signature(f, [], vector, [])
            require(args == [], "unexpected constructor arguments")
            return f"fresh {local(dst)}"
        buf, arg = args
        place, = instruction_fields(buf, "Mut")
        if op == "VecTryReserve":
            signature(f, [("RefMut", vector), ("Value", INDEX)], "Bool", ["Alloc"])
            count, = instruction_fields(arg, "Value")
            return f"reserve {local(dst)} {target(place)} {operand(count)}"
        require(op == "VecExtendFromSlice" and dst is None, "unexpected String heap call")
        signature(f, [("RefMut", vector), ("Ref", view)], "Unit", [])
        src, = instruction_fields(arg, "Shared")
        loan(src)
        return f"extend {target(place)}"

    def statement(stmt):
        kind, data = constructor(stmt)
        if kind == "Call":
            return call(data)
        if kind == "Let":
            dst, rv = instruction_fields(data, "dst", "rv")
            i = local(dst)
            op, arg = constructor(rv)
            if op == "Use":
                return f"assign {i} {operand(arg)}"
            if op == "Len":
                loan(arg)
                return f"lengthOf {i}"
            if op == "Unary":
                operator, src = instruction_fields(arg, "op", "arg")
                require(operator == "Not", "expected a negated reserve test")
                return f"negate {i} {operand(src)}"
            if op == "Struct":
                ty, fields = instruction_fields(arg, "ty", "fields")
                number(ty)
                if ty == error["Struct"] and fields == []:
                    return f"allocError {i}"
                require(ty == key["Struct"], "unexpected owned String type")
                vec, = fields
                return f"wrap {i} {operand(vec)}"
            require(op == "Variant", "unsupported String expression")
            ty, tag, fields = instruction_fields(arg, "ty", "index", "fields")
            number(ty)
            require(ty == result["Enum"], "wrong String result type")
            field, = fields
            return f"variant {i} {number(tag)} {operand(field)}"
        if kind == "If":
            cond, yes, no = instruction_fields(data, "cond", "then_block", "else_block")
            return f"branch {operand(cond)} {block(yes)} {block(no)}"
        if kind == "Drop":
            p, = instruction_fields(data, "place")
            return f"release {target(p)}"
        require(kind == "Return", f"unsupported String instruction {kind}")
        op, = instruction_fields(data, "value")
        return f"exit {operand(op)}"

    def block(rows):
        return "[" + ",\n   ".join(statement(stmt) for stmt in rows) + "]"

    return "  " + block(statements(fn["body"]))


def controls(program):
    """Reproject edited copies of the raw Core, using executable statement indices."""
    functions = program["fns"]
    i, = (i for i, f in enumerate(functions) if name(f) == CLONE)

    def live(rows):
        return [stmt for stmt in rows if "Ghost" not in stmt["kind"]]

    def edit(label):
        changed = functions.copy()
        changed[i] = deepcopy(functions[i])
        body = changed[i]["body"]
        code = [stmt["kind"] for stmt in live(body)]
        if label == "shortReserve":
            code[3]["Call"]["args"][1]["Value"] = {"Const": {"Int": dict(ty="Usize", value="0")}}
        elif label == "backwards":
            test = code[6]["If"]
            test["then_block"], test["else_block"] = test["else_block"], test["then_block"]
        elif label == "missingDrop":
            failure = code[6]["If"]["then_block"]
            failure.remove(live(failure)[2])
        elif label == "missingCopy":
            body.remove(live(body)[7])
        elif label == "duplicateOwner":
            code[8]["Let"]["rv"]["Struct"]["fields"] = [{"Copy": 2}]
        elif label == "wrongResult":
            code[9]["Let"]["rv"]["Variant"]["index"] = 1
        else:
            raise ValueError(label)
        return projection(dict(program, fns=changed), CLONE)

    edits = ("shortReserve", "backwards", "missingDrop", "missingCopy", "duplicateOwner", "wrongResult")
    return "\n\n".join(f"private def {label} : List Step :=\n{edit(label)}" for label in edits)


def render(program):
    proof = Path(__file__).with_name("CloneCore.lean.inc").read_text(encoding="utf-8")
    for marker, body in (("@clone@", projection(program, CLONE)), ("@from@", projection(program, KEY)),
                         ("@controls@", controls(program))):
        require(proof.count(marker) == 1, f"missing or repeated String site {marker}")
        proof = proof.replace(marker, body)
    return proof


def check(work, env):
    program = json.loads((work / "core.json").read_bytes())
    prove_module(work, "CloneCore", "", render(program), env)
    print("String::try_clone and try_from Core reserve, copy and ownership paths plus six controls replayed",
          flush=True)
