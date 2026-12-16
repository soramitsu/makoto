"""Project restore_into from validated linked Core to Lean instructions.

The projection retains register numbers, operands and call modes, tag
tests, payload projections, arm order and returns. Only checked numeric
literals and closed instruction constructors enter the generated code.
"""
from copy import deepcopy
import json
from pathlib import Path

from get_allocation import U8, VALUE, name, original, require
from history_core import CLONE, COPY, RESTORE
from linked_goals import prove_module
from table_updates import INSERT, REMOVE
from undo_core import constructor, instruction_fields, number


def projection(program):
    types, functions = program["types"], program["fns"]
    model = original(program)[VALUE]
    table, key = (slot["ty"] for slot in model["locals"][:2])
    vec, previous = {"Vec": U8}, {"Option": {"Vec": U8}}
    error = types[model["ret"]["Enum"]]["Enum"]["payloads"][1][0]
    decl = types[error["Struct"]]["Struct"]
    require(decl["copy"] is True and decl["fields"] == []
            and decl["name"] == {"module": "prelude", "name": "AllocError"},
            "unexpected allocation error")

    def function(item, params, result, fallible=True):
        f, = (fn for fn in functions if name(fn) == item)
        require(f["params"] == [dict(local=i, mode=mode) for i, (mode, _) in enumerate(params)]
                and [slot["ty"] for slot in f["locals"][:len(params)]] == [ty for _, ty in params]
                and all(slot["ghost"] is False for slot in f["locals"][:len(params)])
                and f["intrinsic"] is None and f["body"]
                and f["effects"] == (["Alloc"] if fallible else []),
                f"unexpected signature for {item}")
        if fallible:
            enum = types[f["ret"]["Enum"]]["Enum"]
            require(enum["origin"] == "Instance" and enum["variants"] == ["Ok", "Err"]
                    and enum["payloads"] == [[result], [error]], f"unexpected result for {item}")
        else:
            require(f["ret"] == result, f"unexpected result for {item}")
        return f

    target = ("RefMut", table)
    fn = function(RESTORE, [target, ("Ref", key), ("Ref", previous)], "Unit")
    clone = function(CLONE, [("Ref", key)], key)
    copy = function(COPY, [("Ref", {"Slice": U8})], vec)
    insert = function(INSERT, [target, ("Value", key), ("Value", vec)], previous)
    remove = function(REMOVE, [target, ("Ref", key)], previous, fallible=False)

    def local(i):
        out = number(i)
        require(i < len(fn["locals"]) and fn["locals"][i]["ghost"] is False, "unknown local")
        return out

    def operand(op):
        kind, arg = constructor(op)
        if kind == "Const":
            require(arg == "Unit", "unexpected constant")
            return ".unit"
        require(kind in ("Copy", "Move"), "unsupported operand")
        return f"(.{kind.lower()} {local(arg)})"

    def place(p):
        base, path = instruction_fields(p, "local", "proj")
        if path == []:
            return f"(.reg {local(base)})"
        variant, field = path
        tag, = instruction_fields(variant, "Variant")
        i, = instruction_fields(field, "Field")
        return f"(.field {local(base)} {number(tag)} {number(i)})"

    def call(data):
        dst, target, args, ghosts = instruction_fields(data, "dst", "callee", "args", "ghost_args")
        fid, = instruction_fields(target, "Fn")
        number(fid)
        require(fid < len(functions) and ghosts == [], "unknown call")
        f, i = functions[fid], local(dst)
        require(f["ret"] == fn["locals"][dst]["ty"], "wrong restore call destination type")
        if f is clone or f is copy:
            src, = args
            p, = instruction_fields(src, "Shared")
            op = "cloneKey" if f is clone else "copyBytes"
            return f"{op} {i} {place(p)}"
        if f is insert:
            table, k, v = args
            dest, = instruction_fields(table, "Mut")
            a, = instruction_fields(k, "Value")
            b, = instruction_fields(v, "Value")
            return f"insertInto {i} {place(dest)} {operand(a)} {operand(b)}"
        require(f is remove, "unexpected restore callee")
        table, k = args
        dest, = instruction_fields(table, "Mut")
        a, = instruction_fields(k, "Shared")
        return f"removeFrom {i} {place(dest)} {place(a)}"

    def pattern(p):
        if p == "Wildcard":
            return ".wild"
        kind, data = constructor(p)
        if kind == "Int":
            require(data in ("0", "1"), "expected a Boolean tag")
            return f".tag {data}"
        require(kind == "Bind", "unsupported pattern")
        tag, binds = instruction_fields(data, "variant", "binds")
        dst, = binds
        return f".bind {number(tag)} {local(dst)}"

    def statement(kind, data, indent):
        if kind == "Call":
            return call(data)
        if kind == "Let":
            dst, rv = instruction_fields(data, "dst", "rv")
            op, arg = constructor(rv)
            i = local(dst)
            if op == "Use":
                return f"assign {i} {operand(arg)}"
            if op == "Tag":
                return f"tagOf {i} {place(arg)}"
            if op == "Load":
                return f"fetch {i} {place(arg)}"
            require(op == "Variant", "unsupported restore expression")
            ty, index, args = instruction_fields(arg, "ty", "index", "fields")
            require(ty == fn["ret"]["Enum"], "unknown return type")
            value, = args
            return f"result {i} {number(index)} {operand(value)}"
        if kind == "Switch":
            scrutinee, arms = instruction_fields(data, "scrutinee", "arms")
            branches = []
            for arm in arms:
                test, stmts = instruction_fields(arm, "pattern", "body")
                branches.append(f"({pattern(test)}, {block(stmts, indent + '    ')})")
            pad = "\n" + indent + "  "
            return f"branch {operand(scrutinee)} [" + pad + ("," + pad).join(branches) + "]"
        if kind == "VariantCheck":
            p, tag = instruction_fields(data, "place", "variant")
            return f"checkTag {place(p)} {number(tag)}"
        if kind == "Drop":
            p, = instruction_fields(data, "place")
            return f"release {place(p)}"
        require(kind == "Return", f"unsupported restore statement {kind}")
        value, = instruction_fields(data, "value")
        return f"exit {operand(value)}"

    def block(stmts, indent):
        terms = []
        for stmt in stmts:
            kind, data = constructor(stmt["kind"])
            if kind != "Ghost":
                terms.append(statement(kind, data, indent))
        return "[" + (",\n" + indent).join(terms) + "]"

    return "  " + block(fn["body"], "   ")


def controls(program):
    """Change one executable operation in each candidate before projecting."""
    functions = program["fns"]
    index, = (i for i, f in enumerate(functions) if name(f) == RESTORE)

    def live(rows):
        return [row for row in rows if "Ghost" not in row["kind"]]

    def arm(rows, switch, branch):
        return live(rows)[switch]["kind"]["Switch"]["arms"][branch]["body"]

    def mask_error(rows, i):
        variant = live(rows)[i]["kind"]["Let"]["rv"]["Variant"]
        variant.update(index=0, fields=[{"Const": "Unit"}])

    def edit(label):
        fs = functions.copy()
        fs[index] = deepcopy(fs[index])
        outer = fs[index]["body"]
        present, absent = arm(outer, 5, 0), arm(outer, 5, 1)
        if label == "maskClone":
            mask_error(arm(outer, 2, 1), 0)
        elif label == "wrongTag":
            cases = live(outer)[5]["kind"]["Switch"]["arms"]
            cases[0]["pattern"]["Int"] = "0"
        elif label == "leakKey":
            failure = arm(present, 3, 1)
            failure.remove(live(failure)[1])
        elif label == "copyOwner":
            args = live(present)[5]["kind"]["Call"]["args"]
            args[1]["Value"] = {"Copy": 8}
        elif label == "maskInsert":
            mask_error(arm(present, 8, 1), 2)
        elif label == "leakRemoved":
            absent.remove(live(absent)[3])
        else:
            raise ValueError(label)
        return projection(dict(program, fns=fs))

    edits = ("maskClone", "wrongTag", "leakKey", "copyOwner", "maskInsert", "leakRemoved")
    return "\n\n".join(f"private def {e} : List Step :=\n{edit(e)}" for e in edits)


def render(program):
    proof = Path(__file__).with_name("RestoreCore.lean.inc").read_text(encoding="utf-8")
    for marker in ("@body@", "@edits@"):
        require(proof.count(marker) == 1, f"missing or repeated restore site {marker}")
    return proof.replace("@body@", projection(program)).replace("@edits@", controls(program))


def check(work, env):
    program = json.loads((work / "core.json").read_bytes())
    prove_module(work, "RestoreCore", "", render(program), env)
    print("restore_into Core execution and six changed instruction outcomes replayed", flush=True)
