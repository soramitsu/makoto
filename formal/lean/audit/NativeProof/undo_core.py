"""Project the validated undo body to the instruction semantics in UndoCore.

The linked observer checks the declarations and validates the program.
This independent pass reads the executable instructions, branch order,
operand modes, field numbers and call targets. Only known instruction
forms and bounded numeric operands can enter the generated Lean code.
"""
from copy import deepcopy
import json
from pathlib import Path

from get_allocation import name, original, require, GET, VALUE
from history_core import UNDO, RESTORE
from linked_goals import prove_module
from table_updates import NEW


def instruction_fields(value, *fields):
    require(isinstance(value, dict) and set(value) == set(fields), f"expected {fields}")
    return (value[field] for field in fields)


def constructor(value):
    require(isinstance(value, dict) and len(value) == 1, "expected one Core constructor")
    return next(iter(value.items()))


def number(value):
    require(type(value) is int and 0 <= value < 2**32, "expected a Core index")
    return str(value)


def projection(program, *, stage="body"):
    reads = original(program)
    types, functions = program["types"], program["fns"]
    store = reads[GET]["locals"][0]["ty"]
    table = reads[VALUE]["locals"][0]["ty"]
    fields = types[types[store["Refined"]]["Refine"]["base"]["Struct"]]["Struct"]["fields"]
    history = fields[1]["ty"]
    require(fields == [dict(name="map", ty=table), dict(name="undo", ty=history)], "unknown store")
    box = history["Option"]["Box"]
    node = types[box["Refined"]]["Refine"]["base"]
    parts = types[node["Struct"]]["Struct"]["fields"]
    string = reads[VALUE]["locals"][1]["ty"]
    prev = {"Option": {"Vec": {"Int": "U8"}}}
    require(parts == [dict(name="key", ty=string), dict(name="prev", ty=prev),
                      dict(name="rest", ty=history), dict(name="depth", ty={"Int": "U64"})],
            "unknown node")
    error = types[reads[VALUE]["ret"]["Enum"]]["Enum"]["payloads"][1][0]

    def function(item):
        f, = (f for f in functions if name(f) == item)
        return f

    def signature(f, params, ret, effects=()):
        return (f["params"] == [dict(local=i, mode=mode) for i, (mode, _) in enumerate(params)]
                and [slot["ty"] for slot in f["locals"][:len(params)]] == [ty for _, ty in params]
                and f["effects"] == list(effects) and f["ret"] == ret)

    def result(f, payload):
        enum = types[f["ret"]["Enum"]]["Enum"]
        require(enum["origin"] == "Instance" and enum["variants"] == ["Ok", "Err"]
                and enum["payloads"] == [[payload], [error]], "unknown result tags")
        return f["ret"]

    undo = function(UNDO)
    restore = function(RESTORE)
    new = function(NEW)
    reply = result(undo, "Bool")
    require(signature(undo, [("RefMut", store)], reply, ["Alloc"])
            and signature(restore, [("RefMut", table), ("Ref", string), ("Ref", prev)],
                          result(restore, "Unit"), ["Alloc"])
            and signature(new, [], table)
            and all(f["intrinsic"] is None and f["body"] for f in (new, undo, restore)),
            "changed undo or callee signature")

    def local(i):
        out = number(i)
        require(i < len(undo["locals"]) and undo["locals"][i]["ghost"] is False, "non-executable local")
        return out

    def operand(op):
        kind, value = constructor(op)
        if kind == "Const":
            b, = instruction_fields(value, "Bool")
            require(type(b) is bool, "expected Boolean literal")
            return f"(.flag {str(b).lower()})"
        require(kind in ("Copy", "Move"), "unsupported operand")
        return f"(.{kind.lower()} {local(value)})"

    def place(p):
        base, steps = instruction_fields(p, "local", "proj")
        b = local(base)
        if steps == []:
            return f"(.reg {b})"
        if len(steps) == 1:
            fld, = instruction_fields(steps[0], "Field")
            return f"(.field {b} {number(fld)})"
        require(len(steps) == 2 and steps[0] == "Deref", "unsupported projection")
        fld, = instruction_fields(steps[1], "Field")
        return f"(.boxed {b} {number(fld)})"

    def call(s):
        dst, target, args, ghost = instruction_fields(s, "dst", "callee", "args", "ghost_args")
        fid, = instruction_fields(target, "Fn")
        number(fid)
        require(fid < len(functions) and ghost == [], "unknown undo call")
        f, out = functions[fid], local(dst)
        ty = undo["locals"][dst]["ty"]
        require(f["ret"] == ty, "wrong undo call destination type")
        if f is new:
            require(args == [], "unexpected table constructor arguments")
            return f"newMap {out}"
        if f is restore:
            dst, k, prev = args
            m, = instruction_fields(dst, "Mut")
            a, = instruction_fields(k, "Shared")
            b, = instruction_fields(prev, "Shared")
            return f"restore {out} {place(m)} {place(a)} {place(b)}"
        require(f["intrinsic"] == {"Heap": "MemReplace"} and f["body"] is None
                and ty in (table, history) and signature(f, [("RefMut", ty), ("Value", ty)], ty),
                "unexpected undo callee")
        dst, src = args
        p, = instruction_fields(dst, "Mut")
        v, = instruction_fields(src, "Value")
        return f"replace {out} {place(p)} {operand(v)}"

    def pattern(p):
        if p == "None":
            return ".absent"
        bind, = instruction_fields(p, "Bind")
        tag, bindings = instruction_fields(bind, "variant", "binds")
        dst, = bindings
        target = "none" if dst is None else f"(some {local(dst)})"
        return f".bind {number(tag)} {target}"

    def statement(kind, s, indent):
        if kind == "Call":
            return call(s)
        if kind == "Let":
            dst, rv = instruction_fields(s, "dst", "rv")
            out = local(dst)
            if rv == "None":
                return f"emptyStack {out}"
            tag, arg = constructor(rv)
            if tag == "Use":
                return f"assign (.reg {out}) {operand(arg)}"
            if tag == "Some":
                return f"someBox {out} {operand(arg)}"
            require(tag == "Variant", "unsupported undo expression")
            ty, index, args = instruction_fields(arg, "ty", "index", "fields")
            require(ty == reply["Enum"], "unexpected result type")
            arg, = args
            return f"result {out} {number(index)} {operand(arg)}"
        if kind == "Switch":
            op, arms = instruction_fields(s, "scrutinee", "arms")
            branches = []
            for arm in arms:
                p, body = instruction_fields(arm, "pattern", "body")
                branches.append(f"({pattern(p)}, {block(body, indent + '    ')})")
            pad = "\n" + indent + "  "
            return f"branch {operand(op)} [" + pad + ("," + pad).join(branches) + "]"
        if kind == "Drop":
            p, = instruction_fields(s, "place")
            return f"release {place(p)}"
        if kind == "Assign":
            dst, src = instruction_fields(s, "place", "src")
            return f"assign {place(dst)} {operand(src)}"
        require(kind == "Return", f"unsupported undo statement {kind}")
        op, = instruction_fields(s, "value")
        return f"exit {operand(op)}"

    def block(body, indent):
        terms = []
        for stmt in body:
            kind, data = constructor(stmt["kind"])
            if kind != "Ghost":
                terms.append(statement(kind, data, indent))
        return "[" + (",\n" + indent).join(terms) + "]"

    if stage != "body":
        def executable(stmts):
            return [s for s in stmts if "Ghost" not in s["kind"]]
        top = executable(undo["body"])
        present = executable(top[3]["kind"]["Switch"]["arms"][1]["body"])
        if stage == "decision":
            return "  " + statement("Switch", present[8]["kind"]["Switch"], "  ")
        outer = " (block " + block(top[4:], "    ") + " (fun _ => .fault))"
        if stage == "final":
            return "  block " + block(present[9:], "         ") + outer
        require(stage == "resume", "unknown interpreter stage")
        code = [statement(*constructor(s["kind"]), "         ") for s in present[5:8]]
        return "  block [" + ",\n         ".join(code) + ", choose] finalSteps"
    return "  " + block(undo["body"], "   ")


def controls(program):
    """Change executable Core, preserving the unedited body and declarations."""
    functions = program["fns"]
    index, = (i for i, f in enumerate(functions) if name(f) == UNDO)

    def live(block):
        return [s for s in block if "Ghost" not in s["kind"]]

    def statement(block, n, kind):
        return live(block)[n]["kind"][kind]

    def alternative(edit):
        fs = functions.copy()
        fs[index] = deepcopy(fs[index])
        branches = statement(fs[index]["body"], 3, "Switch")["arms"]
        empty, main = (arm["body"] for arm in branches)
        failure, success = (arm["body"] for arm in statement(main, 8, "Switch")["arms"])
        if edit == "wrongSwap":
            # The two swaps have the same instruction encoding in Lean.
            # Substituting the map intrinsic must fail before type erasure.
            swap = statement(fs[index]["body"], 1, "Call")
            swap["callee"] = statement(main, 2, "Call")["callee"]
        elif edit == "falsePositive":
            statement(empty, 0, "Let")["rv"]["Variant"]["fields"][0]["Const"]["Bool"] = True
        elif edit == "copyBox":
            statement(main, 0, "Let")["rv"]["Use"] = {"Copy": 5}
        elif edit == "maskFailure":
            variant = statement(failure, 3, "Let")["rv"]["Variant"]
            variant.update(index=0, fields=[{"Const": {"Bool": True}}])
        elif edit == "leakBox":
            success.remove(live(success)[6])
        else:
            raise ValueError(edit)
        stage = "decision" if edit in ("maskFailure", "leakBox") else "body"
        return projection(dict(program, fns=fs), stage=stage)

    try:
        alternative("wrongSwap")
    except ValueError as exc:
        if str(exc) != "wrong undo call destination type":
            raise
    else:
        raise ValueError("accepted a table swap at the history site")

    edits = ("falsePositive", "copyBox", "maskFailure", "leakBox")
    return "\n\n".join(f"private def {edit} :=\n{alternative(edit)}" for edit in edits)


def render(program):
    proof = Path(__file__).with_name("UndoCore.lean.inc").read_text(encoding="utf-8")
    for stage in ("decision", "final", "resume", "body", "edits"):
        marker = f"@{stage}@"
        require(proof.count(marker) == 1, f"expected exactly one {marker} in UndoCore")
        source = controls(program) if stage == "edits" else projection(program, stage=stage)
        proof = proof.replace(marker, source)
    return proof


def check(work, env):
    program = json.loads((work / "core.json").read_bytes())
    prove_module(work, "UndoCore", "", render(program), env)
    print("Replayed undo Core execution and four changed instruction outcomes. "
          "Rejected a mismatched swap specialization.", flush=True)
