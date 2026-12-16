"""Check the executable Core loops modeled by SearchRead.lean.inc.

Only ghost statements, source locations and specification annotations are
erased. The existing collection proofs check the original annotated goals.
The checked operands also generate executable Lean loop bodies. SearchExecution
proves their results against the recursive model on arbitrary valid inputs.
"""
from copy import deepcopy
import json
from pathlib import Path

from get_allocation import BUCKET, FIND, INDEX, U8, VALUE, name, original, require
from linked_goals import prove_module
from receipt_identity import canonical
import search_execution

LENGTH = "string::string::String::byte_len"
AT = "string::string::String::byte_at"
EQUAL = "collections::equal"


def check_bodies(program):
    functions = original(program)
    ids = {}
    for item in (LENGTH, AT, BUCKET, EQUAL, FIND):
        ids[item], = (i for i, f in enumerate(program["fns"]) if name(f) == item)
    string = functions[BUCKET]["locals"][0]["ty"]
    chain = functions[FIND]["locals"][0]["ty"]
    table = functions[VALUE]["locals"][0]["ty"]["Struct"]
    require(program["types"][table]["Struct"]["fields"][0]["ty"] == {"Array": [chain, 4]},
            "search needs four chains")

    def executable(body):
        code = []
        for stmt in body:
            (kind, s), = stmt["kind"].items()
            if kind == "Ghost":
                continue
            if kind == "While":
                s = dict(s, head=executable(s["head"]), body=executable(s["body"]))
                del s["invariants"], s["decreases"]
            if kind == "If":
                s = dict(s, then_block=executable(s["then_block"]), else_block=executable(s["else_block"]))
            code.append({kind: s})
        return code

    def body(item, params, ret, expected):
        f = program["fns"][ids[item]]
        bindings = [dict(local=i, mode="Value" if item == AT and i == 1 else "Ref")
                    for i in range(len(params))]
        require(f["intrinsic"] is None and f["effects"] == [] and f["params"] == bindings
                and [x["ty"] for x in f["locals"][:len(params)]] == params and f["ret"] == ret,
                f"unexpected signature of {item}")
        require(canonical(executable(f["body"])) == canonical(expected), f"changed loop body in {item}")

    def place(i, *proj):
        return dict(local=i, proj=list(proj))

    def use(i):
        return {"Copy": i}

    def literal(n):
        return {"Const": {"Int": dict(ty="Usize", value=str(n))}}

    def let(i, rv):
        return {"Let": dict(dst=i, rv=rv)}

    def assign(i, src):
        return {"Assign": dict(place=place(i), src=use(src))}

    def call(i, target, *args):
        return {"Call": dict(dst=i, callee={"Fn": ids[target]}, args=list(args), ghost_args=[])}

    def ref(i, *proj):
        return {"Shared": place(i, *proj)}

    def binary(i, op, lhs, rhs):
        return let(i, {"Binary": dict(op=op, lhs=use(lhs), rhs=rhs)})

    def ret(value):
        return {"Return": dict(value=value)}

    def branch(cond, *then):
        return {"If": dict(cond=use(cond), then_block=list(then), else_block=[])}

    def loop(start, length, *step):
        # Each loop saves the old index before advancing the cursor.
        limit, cursor, test, saved, inc = range(start + 2, start + 7)
        return [let(start, {"Use": literal(0)}), length,
                let(limit, {"Use": use(start + 1)}), let(cursor, {"Use": use(start)}),
                {"While": dict(cond=use(test), head=[binary(test, "Lt", cursor, use(limit))],
                               body=[let(saved, {"Use": use(cursor)}), binary(inc, "Add", cursor, literal(1)),
                                     assign(cursor, inc), *step])}]

    data = {"Field": 0}
    body(LENGTH, [string], INDEX, [let(1, {"Len": place(0, data)}), ret(use(1))])
    body(AT, [string, INDEX], U8, [
        {"BoundsCheck": dict(dst=2, index=use(1), place=place(0, data))},
        let(3, {"Load": place(0, data, {"Index": 2})}), ret(use(3))])
    body(BUCKET, [string], INDEX, [
        let(1, {"Use": literal(0)}),
        *loop(2, call(3, LENGTH, ref(0)),
              binary(9, "Mul", 1, literal(3)), call(10, AT, ref(0), {"Value": use(7)}),
              let(11, {"Cast": dict(arg=use(10), to="Usize", wrapping=False)}),
              binary(12, "Add", 9, use(11)), binary(13, "Rem", 12, literal(4)), assign(1, 13)),
        ret(use(1))])
    mismatch = ret({"Const": {"Bool": False}})
    body(EQUAL, [string, string], "Bool", [
        call(2, LENGTH, ref(0)), call(3, LENGTH, ref(1)), binary(4, "Ne", 2, use(3)), branch(4, mismatch),
        *loop(5, call(6, LENGTH, ref(0)), call(12, AT, ref(0), {"Value": use(10)}),
              call(13, AT, ref(1), {"Value": use(10)}), binary(14, "Ne", 12, use(13)), branch(14, mismatch)),
        ret({"Const": {"Bool": True}})])
    body(FIND, [chain, string], {"Option": INDEX}, [
        *loop(2, let(3, {"Len": place(0)}),
              {"BoundsCheck": dict(dst=9, index=use(7), place=place(0))},
              call(10, EQUAL, ref(0, {"Index": 9}, data), ref(1)),
              branch(10, let(11, {"Some": use(7)}), ret(use(11)))),
        let(12, "None"), ret(use(12))])


def check_inputs(program):
    check_bodies(program)
    controls = []
    for item, path, new in [
        (BUCKET, (3, "Let", "rv", "Binary", "rhs", "Const", "Int", "value"), "2"),
        (EQUAL, (4, "Call", "args", 0, "Shared", "local"), 0),
        (FIND, (3, "BoundsCheck", "index", "Copy"), 5),
        (FIND, (5, "If", "then_block", 0, "kind", "Let", "rv", "Some", "Copy"), 5),
    ]:
        changed = deepcopy(program)
        f, = (f for f in changed["fns"] if name(f) == item)
        loop, = (s["kind"]["While"] for s in f["body"] if "While" in s["kind"])
        node = loop["body"][path[0]]["kind"]
        for k in path[1:-1]:
            node = node[k]
        node[path[-1]] = new
        try:
            check_bodies(changed)
        except ValueError as error:
            if str(error) == f"changed loop body in {item}":
                controls.append((item, changed))
                continue
            raise
        raise ValueError(f"accepted changed search body in {item}")
    return controls


def check(work, env):
    program = json.loads((work / "core.json").read_bytes())
    changes = check_inputs(program)
    template = Path(__file__).with_name("SearchRead.lean.inc").read_text(encoding="utf-8")
    prove_module(work, "SearchRead", "", template, env)
    proof = Path(__file__).with_name("SearchExecution.lean.inc").read_text(encoding="utf-8")
    prove_module(work, "SearchExecution", "", search_execution.render(proof, program, changes, EQUAL), env)
    print("Checked hash, equality, first-match lookup and allocation replies. "
          "Rejected four changed loops and proved their counterexamples.", flush=True)
