"""Expose the four VecNew calls and both constructors of the empty store.

Resolve function and nominal type identities in the validated Core. Carry
the local numbers and ownership modes into Lean, including array order and
the conversion from the store's field record to the refined store.
"""
from copy import deepcopy
import json
from pathlib import Path

from get_allocation import U8, name, require
import history_core
from linked_goals import prove_module
from receipt_identity import canonical
from table_updates import NEW, check_bodies, executable
from undo_core import constructor, instruction_fields, number


def project(program):
    check_bodies(program)
    history_core.check_bodies(program)
    functions, types = program["fns"], program["types"]

    def nominal(kind, label):
        i, = (i for i, t in enumerate(types) if kind in t and name(t[kind]) == label)
        return i, types[i][kind]

    def record(label, fields, origin=None):
        i, decl = nominal("Struct", label)
        expected = [dict(name=field, ty=ty) for field, ty in fields]
        require(decl["copy"] is False and decl.get("origin") == origin
                and canonical(decl["fields"]) == canonical(expected), f"wrong fields of {label}")
        return {"Struct": i}

    vector = {"Vec": U8}
    key = record("string::String", [("storage", vector)])
    entry = record("prelude::(string::String,Vec<u8>)", [("0", key), ("1", vector)], "Tuple")
    chain = {"Vec": entry}
    array = {"Array": [chain, 4]}
    table = record("collections::HashMap<string::String,Vec<u8>>", [("buckets", array)], "Instance")
    node, _ = nominal("Refine", "kvstore::UndoNode")
    stack = {"Option": {"Box": {"Refined": node}}}
    raw = record("kvstore::{fields#Store}", [("map", table), ("undo", stack)])
    store_id, refinement = nominal("Refine", "kvstore::Store")
    require(canonical(refinement["base"]) == canonical(raw), "wrong store representation")
    store = {"Refined": store_id}

    def function(label, result, locals_, heap=False):
        i, = (i for i, fn in enumerate(functions) if name(fn) == label)
        fn = functions[i]
        slots = [(x["ty"], x["mutable"], x["ghost"]) for x in fn["locals"]]
        expected = [(ty, False, False) for ty in locals_]
        require(fn["params"] == [] and fn["effects"] == [] and fn["test"] is False and fn["public"] is True
                and canonical((fn["ret"], slots)) == canonical((result, expected)), f"wrong signature of {label}")
        if heap:
            require(fn["body"] is None and fn["intrinsic"] == {"Heap": "VecNew"}, "expected VecNew")
        else:
            require(fn["intrinsic"] is None and fn["body"], f"missing body of {label}")
        return i

    new_vec = function("@builtin::vec_new<(string::String,Vec<u8>)>", chain, [], heap=True)
    new_map = function(NEW, table, [chain] * 4 + [array, table])
    new_store = function(history_core.CREATE, store, [table, stack, raw, store])

    def body(i):
        rows = functions[i]["body"]
        for stmt in rows:
            if "Ghost" in stmt["kind"]:
                kind, arg = constructor(stmt["kind"]["Ghost"])
                require(kind in ("Assert", "LemmaCall"), "unexpected ghost statement")
                if kind == "Assert":
                    instruction_fields(arg, "hint", "prop")
                else:
                    instruction_fields(arg, "lemma", "args")
        return executable(rows)

    def emit(i, rows):
        fn = functions[i]

        def local(j, ty):
            n = number(j)
            require(j < len(fn["locals"]) and canonical(fn["locals"][j]["ty"]) == canonical(ty),
                    "wrong constructor local")
            return n

        def operand(op, ty):
            mode, src = constructor(op)
            require(mode in ("Move", "Copy"), "unexpected constructor operand")
            return f"(.{mode.lower()} {local(src, ty)})"

        def step(row):
            kind, data = constructor(row)
            if kind == "Call":
                dst, callee, args, ghosts = instruction_fields(data, "dst", "callee", "args", "ghost_args")
                target, = instruction_fields(callee, "Fn")
                number(target)
                require(args == [] and ghosts == 0, "unexpected constructor argument")
                if i == new_map:
                    require(target == new_vec, "expected fresh bucket")
                    return "fresh make " + local(dst, chain)
                require(target == new_map, "expected fresh table")
                return "invoke result " + local(dst, table)
            if kind == "Return":
                op, = instruction_fields(data, "value")
                return "exit " + operand(op, fn["ret"])
            require(kind == "Let", "unexpected constructor instruction")
            dst, rv = instruction_fields(data, "dst", "rv")
            if rv == "None":
                return "emptyStack " + local(dst, stack)
            kind, value = constructor(rv)
            if kind == "Array":
                require(type(value) is list and len(value) == 4, "expected four buckets")
                return f"array4 {local(dst, array)} " + " ".join(operand(x, chain) for x in value)
            if kind == "Coerce":
                return f"refineStore {local(dst, store)} {operand(value, raw)}"
            require(kind == "Struct", "unexpected constructor expression")
            ty, fields = instruction_fields(value, "ty", "fields")
            number(ty)
            if i == new_map:
                require(ty == table["Struct"], "wrong table record")
                source, = fields
                return f"wrapTable {local(dst, table)} {operand(source, array)}"
            require(ty == raw["Struct"], "wrong store record")
            data, history = fields
            return f"wrapStore {local(dst, raw)} {operand(data, table)} {operand(history, stack)}"

        return "  [" + ",\n   ".join(map(step, rows)) + "]"

    return {label: (i, body(i)) for label, i in (("table", new_map), ("store", new_store))}, emit


def render(program):
    methods, emit = project(program)
    template = Path(__file__).with_name("FreshCore.lean.inc").read_text(encoding="utf-8")
    code = {label: emit(i, rows) for label, (i, rows) in methods.items()}

    def change(label, edit):
        i, rows = methods[label]
        changed = deepcopy(rows)
        edit(changed)
        result = emit(i, changed)
        require(result != code[label], "ineffective constructor edit")
        return result

    def array(rows):
        return rows[4]["Let"]["rv"]["Array"]

    def copied(rows):
        array(rows)[1] = {"Copy": 1}

    def reordered(rows):
        items = array(rows)
        items[0], items[3] = items[3], items[0]

    code.update({
        "missing": change("table", lambda rows: rows.pop(2)),
        "copied": change("table", copied),
        "duplicate": change("table", lambda rows: array(rows)[3].update(Move=0)),
        "reordered": change("table", reordered),
        "missingHistory": change("store", lambda rows: rows.pop(1)),
        "lostCoerce": change("store", lambda rows: rows.pop(3)),
        "copiedStore": change("store", lambda rows: rows[4]["Return"].update(value={"Copy": 3})),
    })
    for label, body in code.items():
        marker = f"@{label}@"
        require(template.count(marker) == 1, f"expected one FreshCore marker {marker}")
        template = template.replace(marker, body)
    return template


def check(work, env):
    program = json.loads((work / "core.json").read_bytes())
    prove_module(work, "FreshCore", "", render(program), env)
    print("Executed the table and store constructors and checked seven changed paths.", flush=True)
