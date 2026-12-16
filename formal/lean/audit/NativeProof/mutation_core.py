"""Project the executable HashMap methods, preserving calls, moves and exits."""
from copy import deepcopy
import json
from pathlib import Path

from get_allocation import BUCKET, FIND, INDEX, U8, VALUE, name, require
from linked_goals import prove_module
from receipt_identity import canonical
from table_updates import APPEND, ERASE, INSERT, REMOVE, REPLACE, check_bodies, executable
from undo_core import constructor, instruction_fields, number


def project(program):
    # The validated program supplies nominal IDs, callee signatures and
    # ghost arities. Also check every executable local, including temporaries.
    check_bodies(program)
    fns = program["fns"]

    def function(op):
        fn, = (f for f in fns if name(f) == op)
        return fn

    table, key = (x["ty"] for x in function(VALUE)["locals"][:2])
    chain = function(FIND)["locals"][0]["ty"]
    entry, vec = chain["Vec"], {"Vec": U8}
    reply = function(VALUE)["ret"]
    error = program["types"][reply["Enum"]]["Enum"]["payloads"][1][0]
    old, pos = {"Option": vec}, {"Option": INDEX}
    layouts = {
        INSERT: [table, key, vec, INDEX, INDEX, INDEX, pos, reply, INDEX, INDEX,
                 vec, vec, old, reply, INDEX, entry, "Bool", "Bool", "Bool", error, reply, old, reply],
        REMOVE: [table, key, INDEX, INDEX, INDEX, pos, old, INDEX, INDEX, entry, entry,
                 vec, vec, vec, vec, old],
    }
    # Erasure keeps only the arity of proof arguments. Check the input
    # shape first so a different instruction cannot hide inside Ghost.
    def validate(rows):
        for row in rows:
            step, _, _ = instruction_fields(row, "kind", "site", "span")
            kind, arg = constructor(step)
            if kind == "Ghost":
                lemma, = instruction_fields(arg, "LemmaCall")
                instruction_fields(lemma, "lemma", "args")
            elif kind == "Call":
                require(type(arg["ghost_args"]) is list, "expected a ghost argument list")
            elif kind == "Switch":
                for arm in arg["arms"]:
                    validate(arm["body"])
            elif kind == "If":
                validate(arg["then_block"])
                validate(arg["else_block"])

    bodies = {}
    for item, types in layouts.items():
        fn = function(item)
        modes = ("RefMut", "Value", "Value") if item == INSERT else ("RefMut", "Ref")
        params = [dict(local=i, mode=mode) for i, mode in enumerate(modes)]
        result = reply if item == INSERT else old
        require(canonical([fn["params"], fn["ret"]]) == canonical([params, result]),
                f"changed table interface in {item}")
        actual = [(slot["ty"], slot["mutable"], slot["ghost"]) for slot in fn["locals"]]
        expected = [(ty, item == REMOVE and i == 10, False) for i, ty in enumerate(types)]
        require(canonical(actual) == canonical(expected) and fn["public"] is True and fn["test"] is False,
                f"changed table locals or visibility in {item}")
        validate(fn["body"])
        bodies[item] = executable(fn["body"])

    def operand(op):
        kind, index = constructor(op)
        require(kind in ("Copy", "Move"), "unknown table operand")
        return f"(.{kind.lower()} {number(index)})"

    def place(p):
        base, path = instruction_fields(p, "local", "proj")
        require(path == [], "expected an entire local")
        return number(base)

    def arg(a, mode):
        v, = instruction_fields(a, mode)
        return v

    def bucket(p):
        base, path = instruction_fields(p, "local", "proj")
        first, second = path
        field, = instruction_fields(first, "Field")
        reg, = instruction_fields(second, "Index")
        require(number(base) == number(field) == "0", "expected table.buckets")
        return number(reg)

    def call(c):
        dst, target, args, ghosts = instruction_fields(c, "dst", "callee", "args", "ghost_args")
        i, = instruction_fields(target, "Fn")
        number(i)
        fn = fns[i]
        item = name(fn)
        out = number(dst)
        require(ghosts == (2 if item in (REPLACE, ERASE, APPEND) else 0), "unexpected ghost arity")

        def value(n):
            return operand(arg(args[n], "Value"))

        if item == BUCKET:
            return f'hashKey {out} {place(arg(args[0], "Shared"))}'
        if item == FIND:
            return f'findKey {out} {bucket(arg(args[0], "Shared"))} {place(arg(args[1], "Shared"))}'
        if item in (REPLACE, ERASE, APPEND):
            op = {REPLACE: "replaceAt", ERASE: "eraseAt", APPEND: "appendAt"}[item]
            slot = bucket(arg(args[0], "Mut"))
            return f"{op} {out} {slot} " + " ".join(value(n) for n in range(1, len(args)))
        if fn["intrinsic"] == {"Heap": "VecNew"}:
            require(args == [] and fn["ret"] == vec, "expected a fresh byte vector")
            return f"empty {out}"
        require(fn["intrinsic"] == {"Heap": "MemReplace"} and fn["ret"] == vec, "expected vector exchange")
        base, path = instruction_fields(arg(args[0], "Mut"), "local", "proj")
        require(canonical(path) == canonical([{"Field": 1}]), "expected pair value field")
        return f"swap {out} {number(base)} {value(1)}"

    def assign(data):
        i, rv = instruction_fields(data, "dst", "rv")
        dst = number(i)
        if rv == "None":
            return f"absent {dst}"
        kind, arg = constructor(rv)
        if kind in ("Use", "Some"):
            op = "assign" if kind == "Use" else "present"
            return f"{op} {dst} {operand(arg)}"
        if kind == "Unary":
            op, x = instruction_fields(arg, "op", "arg")
            require(op == "Not", "expected a negation")
            return f"negate {dst} {operand(x)}"
        if kind == "Struct":
            t, fields = instruction_fields(arg, "ty", "fields")
            number(t)
            if t == error["Struct"]:
                require(fields == [], "expected empty allocation error")
                return f"allocError {dst}"
            k, v = fields
            require(t == entry["Struct"], "expected an entry")
            return f"pack {dst} {operand(k)} {operand(v)}"
        require(kind == "Variant", "unexpected mutation expression")
        t, tag, fields = instruction_fields(arg, "ty", "index", "fields")
        x, = fields
        require(number(t) == number(reply["Enum"]) and tag in (0, 1), "unexpected result")
        return f"result {dst} {number(tag)} {operand(x)}"

    def step(row, pad):
        kind, data = constructor(row)
        if kind == "Call":
            return call(data)
        if kind == "Let":
            return assign(data)
        if kind == "Drop":
            return "release " + place(arg(data, "place"))
        if kind == "BoundsCheck":
            i, idx, p = instruction_fields(data, "dst", "index", "place")
            require(canonical(p) == canonical(dict(local=0, proj=[{"Field": 0}])), "expected bucket bound")
            return f"bounds {number(i)} {operand(idx)}"
        if kind == "Return":
            return "exit " + operand(arg(data, "value"))
        if kind == "If":
            cond, yes, no = instruction_fields(data, "cond", "then_block", "else_block")
            op = f"branch {operand(cond)}"
        else:
            require(kind == "Switch", "unsupported table instruction")
            cond, arms = instruction_fields(data, "scrutinee", "arms")
            hit, miss = arms
            dst = arg(hit["pattern"], "Some")
            require(miss["pattern"] == "None", "unexpected miss pattern")
            op = f"select {operand(cond)} {number(dst)}"
            yes, no = hit["body"], miss["body"]
        return op + "\n" + pad + "  " + block(yes, pad + "   ") + "\n" + pad + "  " + block(no, pad + "   ")

    def block(rows, pad):
        return "[" + (",\n" + pad).join(step(row, pad) for row in rows) + "]"

    return bodies, lambda rows: "  " + block(rows, "   ")


def controls(bodies, code):
    # Slot 3 and entry 1 in the counterexamples are distinct indices.
    # None of these changes require a new call or a new Core constructor.
    def changed(item, label):
        rows = deepcopy(bodies[item])
        hit, miss = (a["body"] for a in rows[4]["Switch"]["arms"])
        if label in ("wrongReplace", "wrongErase"):
            hit[1]["Call"]["args"][1]["Value"] = {"Copy": 4 if item == INSERT else 3}
        elif label == "missingKeyDrop":
            del hit[6]
        elif label == "copiedEntry":
            miss[2]["Call"]["args"][1]["Value"] = {"Copy": 15}
        elif label == "ignoredDenial":
            miss[5]["If"]["then_block"] = []
        elif label == "missingExchange":
            del hit[5]
        elif label == "missingPairDrop":
            del hit[8]
        else:
            require(label == "missingBound", "unknown mutation")
            del hit[0]
        return f"private def {label} : List Step :=\n" + code(rows)

    return "\n\n".join(changed(item, label) for item, labels in [
        (INSERT, ["wrongReplace", "missingKeyDrop", "copiedEntry", "ignoredDenial"]),
        (REMOVE, ["wrongErase", "missingExchange", "missingPairDrop", "missingBound"]),
    ] for label in labels)


def render(program):
    bodies, code = project(program)
    source = Path(__file__).with_name("MutationCore.lean.inc").read_text(encoding="utf-8")
    for marker, body in [("@insert@", code(bodies[INSERT])), ("@remove@", code(bodies[REMOVE])),
                         ("@controls@", controls(bodies, code))]:
        require(source.count(marker) == 1, f"missing or repeated mutation site {marker}")
        source = source.replace(marker, body)
    return source


def check(work, env):
    program = json.loads((work / "core.json").read_bytes())
    prove_module(work, "MutationCore", "", render(program), env)
    print("Replayed try_insert, remove and eight changed HashMap instruction paths.", flush=True)
