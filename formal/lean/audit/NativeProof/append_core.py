"""Project append_entry and append_selected at the linked store's entry type."""
from copy import deepcopy
import json
from pathlib import Path

from get_allocation import FIND, INDEX, U8, VALUE, name, original, require
from linked_goals import prove_module
from receipt_identity import canonical
from table_updates import APPEND, PUSH, check_bodies, executable
from undo_core import constructor, instruction_fields, number


def check_block(rows):
    # Inspect the raw proof-only forms before executable() removes them
    # or reduces a call's ghost arguments to their count.
    require(type(rows) is list, "expected an append block")
    for row in rows:
        stmt, _, _ = instruction_fields(row, "kind", "site", "span")
        kind, arg = constructor(stmt)
        if kind == "Ghost":
            data, = instruction_fields(arg, "LemmaCall")
            lemma, args = instruction_fields(data, "lemma", "args")
            number(lemma)
            require(type(args) is list, "bad append lemma arguments")
        elif kind == "Call":
            require(arg.get("ghost_args") == [], "unexpected append ghost arguments")
        elif kind == "If":
            check_block(arg["then_block"])
            check_block(arg["else_block"])
        elif kind == "Switch":
            require(type(arg["arms"]) is list, "bad append arms")
            for arm in arg["arms"]:
                check_block(arm["body"])


def project(program):
    reads = original(program)
    types, functions = program["types"], program["fns"]
    chain = reads[FIND]["locals"][0]["ty"]
    entry, key = chain["Vec"], reads[VALUE]["locals"][1]["ty"]
    put, = (i for i, fn in enumerate(functions) if name(fn) == PUSH)
    outer, = (i for i, fn in enumerate(functions) if name(fn) == APPEND)
    check_block(functions[put]["body"])
    check_block(functions[outer]["body"])
    check_bodies(program)
    result = functions[put]["ret"]
    tag = types[result["Enum"]]["Enum"]
    error = tag["payloads"][1][0]
    pair = types[entry["Struct"]]["Struct"]
    err = types[error["Struct"]]["Struct"]
    fields = [dict(name="0", ty=key), dict(name="1", ty={"Vec": U8})]
    require(pair["origin"] == "Tuple" and pair["copy"] is False
            and canonical(pair["fields"]) == canonical(fields), "unexpected append entry")
    require(name(err) == "prelude::AllocError" and err["copy"] is True and err["fields"] == []
            and name(tag) == "prelude::Result<(),prelude::AllocError>", "unexpected append result")

    def signature(i, modes, locals_, ret, effect, heap=None):
        fn = functions[i]
        params = [dict(local=j, mode=mode) for j, mode in enumerate(modes)]
        slots = [(l["ty"], l["mutable"], l["ghost"]) for l in fn["locals"]]
        expected = [(ty, False, j < len(modes) and modes[j] == "Ghost") for j, ty in enumerate(locals_)]
        require(canonical((fn["params"], slots, fn["ret"])) == canonical((params, expected, ret))
                and fn["effects"] == (["Alloc"] if effect else []) and fn["test"] is False,
                f"unexpected signature or local in {name(fn)}")
        if heap is None:
            require(fn["intrinsic"] is None and fn["public"] is False and fn["body"], "bad append body")
        else:
            require(fn["intrinsic"] == {"Heap": heap} and fn["body"] is None, "bad append intrinsic")

    modes = ["RefMut", "Value"]
    signature(put, modes, [chain, entry, "Bool", "Bool", "Bool", error, result, result], result, True)
    signature(outer, modes + ["Ghost", "Ghost"],
              [chain, entry, {"Seq": chain}, "MathInt", result, result, "Bool"], "Bool", True)

    def emit(rows, fn):
        slots = functions[fn]["locals"]

        def local(i):
            value = number(i)
            require(0 < i < len(slots) and slots[i]["ghost"] is False, "bad append register")
            return value

        def operand(arg):
            kind, v = constructor(arg)
            if kind == "Const":
                if v == "Unit":
                    return ".unit"
                b, = instruction_fields(v, "Bool")
                require(type(b) is bool, "bad append Boolean")
                return f"(.flag {str(b).lower()})"
            require(kind in ("Move", "Copy"), "bad append operand")
            return f"(.{kind.lower()} {local(v)})"

        def call(data):
            dst, callee, args, ghosts = instruction_fields(data, "dst", "callee", "args", "ghost_args")
            i, = instruction_fields(callee, "Fn")
            number(i)
            require(i < len(functions) and ghosts == 0, "unknown append target")
            loan, incoming = args
            require(canonical(loan) == canonical({"Mut": dict(local=0, proj=[])}), "bad bucket loan")
            value, = instruction_fields(incoming, "Value")
            if i == put:
                require(fn == outer, "unexpected recursive append")
                return f"invoke helper {local(dst)} {operand(value)}"
            require(fn == put, "unexpected append wrapper target")
            if dst is None:
                signature(i, modes, [chain, entry], "Unit", False, "VecPush")
                return f"push {operand(value)}"
            signature(i, modes, [chain, INDEX], "Bool", True, "VecTryReserve")
            literal, = instruction_fields(value, "Const")
            n, = instruction_fields(literal, "Int")
            ty, text = instruction_fields(n, "ty", "value")
            require(ty == "Usize" and type(text) is str and text.isascii() and text.isdecimal()
                    and int(text) < 2**64 and str(int(text)) == text, "bad reservation constant")
            return f"reserve {local(dst)} {text}"

        def statement(row):
            kind, data = constructor(row)
            if kind == "Call":
                return call(data)
            if kind == "Let":
                dst, rv = instruction_fields(data, "dst", "rv")
                j = local(dst)
                op, arg = constructor(rv)
                if op == "Use":
                    return f"assign {j} {operand(arg)}"
                if op == "Unary":
                    unary, source = instruction_fields(arg, "op", "arg")
                    require(unary == "Not", "unexpected append guard")
                    return f"negate {j} {operand(source)}"
                if op == "Struct":
                    require(canonical(arg) == canonical(dict(ty=error["Struct"], fields=[])),
                            "expected empty AllocError")
                    return f"allocError {j}"
                require(op == "Variant", "bad append expression")
                ty, index, args = instruction_fields(arg, "ty", "index", "fields")
                require(number(ty) == number(result["Enum"]) and index in (0, 1), "bad append variant")
                value, = args
                return f"variant {j} {number(index)} {operand(value)}"
            if kind == "If":
                cond, yes, no = instruction_fields(data, "cond", "then_block", "else_block")
                return f"branch {operand(cond)} {block(yes)} {block(no)}"
            if kind == "Drop":
                place, = instruction_fields(data, "place")
                i, path = instruction_fields(place, "local", "proj")
                require(path == [], "bad append drop")
                return f"release {local(i)}"
            if kind == "Switch":
                arg, arms = instruction_fields(data, "scrutinee", "arms")
                branches = []
                for arm in arms:
                    pat, body = instruction_fields(arm, "pattern", "body")
                    bind, = instruction_fields(pat, "Bind")
                    tag, binds = instruction_fields(bind, "variant", "binds")
                    require(tag in (0, 1) and binds == [None], "bad append arm")
                    branches.append(f"({number(tag)}, {block(body)})")
                return f"switchOn {operand(arg)} [" + ", ".join(branches) + "]"
            require(kind == "Return", "unexpected append statement")
            value, = instruction_fields(data, "value")
            return f"exit {operand(value)}"

        def block(code):
            return "[" + ", ".join(map(statement, code)) + "]"

        return "  [" + ",\n   ".join(map(statement, rows)) + "]"

    inner = executable(functions[put]["body"])
    wrapper = executable(functions[outer]["body"])
    return inner, wrapper, lambda rows: emit(rows, put), lambda rows: emit(rows, outer)


def controls(inner, wrapper, helper, selected):
    for label in ("reserveTwo", "lostEntry", "copiedEntry", "skippedPush", "badGuard"):
        changed = deepcopy(inner)
        if label == "reserveTwo":
            changed[0]["Call"]["args"][1]["Value"]["Const"]["Int"]["value"] = "2"
        elif label == "lostEntry":
            del changed[3]["If"]["then_block"][2]
        elif label == "copiedEntry":
            changed[4]["Call"]["args"][1]["Value"] = {"Copy": 1}
        elif label == "skippedPush":
            del changed[4]
        else:
            changed[3]["If"]["cond"] = {"Copy": 3}
        yield f"private def {label} : List Step :=\n{helper(changed)}"
    for label in ("copiedInput", "hiddenError"):
        changed = deepcopy(wrapper)
        if label == "copiedInput":
            changed[0]["Call"]["args"][1]["Value"] = {"Copy": 1}
        else:
            changed[2]["Switch"]["arms"][0]["body"][0]["Return"]["value"]["Const"]["Bool"] = True
        yield f"private def {label} (helper : List Step) : List Step :=\n{selected(changed)}"


def render(program):
    inner, wrapper, helper, selected = project(program)
    text = Path(__file__).with_name("AppendCore.lean.inc").read_text(encoding="utf-8")
    for site, code in [("@helper@", helper(inner)), ("@selected@", selected(wrapper)),
                       ("@controls@", "\n\n".join(controls(inner, wrapper, helper, selected)))]:
        require(text.count(site) == 1, f"missing or repeated append site {site}")
        text = text.replace(site, code)
    return text


def check(work, env):
    program = json.loads((work / "core.json").read_bytes())
    prove_module(work, "AppendCore", "", render(program), env)
    print("Replayed append_entry and append_selected and seven changed instruction paths.", flush=True)
