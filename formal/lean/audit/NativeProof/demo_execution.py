"""Independently specialize the validated demo and check its observable behavior.

Only closed data and finite result tags control the entry. Explore every reply
to a store call, keeping hit bytes symbolic. The comparison loop is checked
once, at all valid lengths, by the induction in DemoExecution.lean.inc.
"""
from copy import deepcopy
import json
from pathlib import Path

from linked_goals import prove_module
from receipt_identity import canonical, tagged


def require(condition, message):
    if not condition:
        raise ValueError(message)


def field(obj):
    require(isinstance(obj, dict) and len(obj) == 1, f"unexpected Core node {obj}")
    return next(iter(obj.items()))


def name(f):
    n = f["name"]
    return n["module"] + "::" + n["name"]


def function(p, target):
    f, = (f for f in p["fns"] if name(f) == target)
    require(f["body"] and f["intrinsic"] is None and set(f) == {
        "body", "decreases", "effects", "ensures", "intrinsic", "locals", "name",
        "params", "public", "requires", "ret", "span", "test",
    }, f"expected an ordinary total body for {target}")
    return f


def comparison(p):
    """Check the precise model used for the induction and six binder lists."""
    f = function(p, "main::same_bytes")
    byte = {"Int": "U8"}
    size = {"Int": "Usize"}
    require(f["params"] == [{"mode": "Ref", "local": i} for i in (0, 1)] and f["ret"] == "Bool"
            and [local["ty"] for local in f["locals"]] ==
            [{"Slice": byte}] * 2 + [size, size, "Bool"] + [size] * 4 + ["Bool"] + [size] * 3
            + [byte, size, byte, "Bool"], "unexpected comparison locals")

    def plain(x):
        if isinstance(x, list):
            return [plain(v) for v in x]
        if isinstance(x, dict):
            return {k: plain(v) for k, v in x.items() if k not in ("span", "ty")}
        return x

    def place(local, *proj):
        return dict(local=local, proj=list(proj))

    def use(i):
        return {"Copy": i}

    def lit(n):
        return {"Const": {"Int": {"ty": "Usize", "value": str(n)}}}

    def binary(op, i, rhs):
        return {"Binary": dict(lhs=use(i), op=op, rhs=rhs)}

    def op(s, tag, **args):
        return dict(site=s, kind={tag: args})

    def let(s, dst, rv):
        return op(s, "Let", dst=dst, rv=rv)

    def ret(s, value):
        return op(s, "Return", value={"Const": {"Bool": value}})

    def stop(s, cond):
        return op(s, "If", cond=use(cond), then_block=[ret(s + 1, False)], else_block=[])

    def lift(i):
        return {"kind": {"Lift": {"kind": {"Local": i}}}}

    def spec(tag, a, b):
        return {"kind": {"Binary": [tag, a, b]}}

    def block(stmts):
        return [dict(site=s["site"], kind=s["kind"]) for s in stmts]

    # Preserve site numbers, operand order and the exact saved index.
    actual = deepcopy(f["body"])
    loop = actual[8]["kind"]["While"]
    for part in ("head", "body"):
        loop[part] = block(loop[part])
    for branch in (actual[3], loop["body"][8]):
        node = branch["kind"]["If"]
        node["then_block"] = block(node["then_block"])
    inv = spec("And", spec("Le", lift(5), lift(8)), spec("Le", lift(8), lift(7)))
    require(plain(loop.pop("invariants")) == [dict(origin="Inline", prop=inv)]
            and plain(loop.pop("decreases")) == [spec("Sub", lift(7), lift(8))],
            "changed comparison invariant or rank")
    expected = [
        let(0, 2, {"Len": place(0)}), let(1, 3, {"Len": place(1)}),
        let(2, 4, binary("Ne", 2, use(3))), stop(3, 4),
        let(5, 5, {"Use": lit(0)}), let(6, 6, {"Len": place(0)}),
        let(7, 7, {"Use": use(6)}), let(8, 8, {"Use": use(5)}),
        op(9, "While", cond=use(9), head=[let(10, 9, binary("Lt", 8, use(7)))], body=[
            let(11, 10, {"Use": use(8)}), let(12, 11, binary("Add", 8, lit(1))),
            op(13, "Assign", place=place(8), src=use(11)),
            op(14, "BoundsCheck", dst=12, index=use(10), place=place(0)),
            let(15, 13, {"Load": place(0, {"Index": 12})}),
            op(16, "BoundsCheck", dst=14, index=use(10), place=place(1)),
            let(17, 15, {"Load": place(1, {"Index": 14})}),
            let(18, 16, binary("Ne", 13, use(15))), stop(19, 16),
        ]), ret(21, True),
    ]
    require(canonical(block(actual)) == canonical(expected), "changed comparison Core")


# The only abstract run-time values in this projection. In particular a hit
# payload is distinct from all byte constants, including the empty string.
STORE, KEY, HIT = object(), object(), object()


def literal(c):
    kind, arg = field(c)
    if kind == "Int" and arg["ty"] in ("U32", "U8"):
        return int(arg["value"])
    if kind == "Bool":
        return arg
    if kind == "Bytes":
        return bytes(arg)
    raise ValueError(f"unexpected demo literal {kind}")


def array(p, i):
    c = p["consts"][i]
    data = c["value"]["kind"]["Array"]
    require(c["ty"] == {"Array": [{"Int": "U8"}, len(data)]}, "expected byte array")
    return bytes(int(x["kind"]["Int"]) for x in data)


def visit(p, stmts, locals_, call):
    """Follow the Core until return or a call, passing a continuation to call."""
    def value(op):
        k, x = field(op)
        if k == "Const":
            return literal(x)
        require(k in ("Move", "Copy"), f"unexpected operand {op}")
        return locals_.pop(x) if k == "Move" else locals_[x]

    def load(place):
        x = locals_[place["local"]]
        proj = place["proj"]
        for i in range(0, len(proj), 2):
            require(proj[i:i + 2] == [{"Variant": x[0]}, {"Field": 0}], "invalid demo payload")
            x = x[1]
        return x

    def argument(op):
        mode, x = field(op)
        if mode == "Const":
            return array(p, x)
        if mode == "Value":
            return value(x)
        require(mode in ("Shared", "Mut"), "unexpected argument")
        return load(x)

    while stmts:
        k, s = field(stmts[0]["kind"])
        stmts = stmts[1:]
        if k == "Let":
            op, x = field(s["rv"])
            if op == "Use":
                v = value(x)
            elif op == "Unary" and x["op"] == "Not":
                v = not value(x["arg"])
            elif op == "Binary" and x["op"] == "Eq":
                v = value(x["lhs"]) == value(x["rhs"])
            elif op == "Tag":
                v = load(x)[0]
            elif op == "Load":
                v = load(x)
            else:
                raise ValueError(f"unexpected demo expression {op}")
            locals_[s["dst"]] = v
        elif k == "VariantCheck":
            require(load(s["place"])[0] == s["variant"], "variant fault in demo")
        elif k == "If":
            stmts = s["then_block" if value(s["cond"]) else "else_block"] + stmts
        elif k == "Switch":
            tag = value(s["scrutinee"])[0]
            require([a["pattern"] for a in s["arms"]] ==
                    [{"Bind": dict(variant=i, binds=[None])} for i in (0, 1)], "unexpected put arms")
            stmts = s["arms"][tag]["body"] + stmts
        elif k == "Call":
            f = p["fns"][s["callee"]["Fn"]]
            args = [argument(a) for a in s["args"]]
            require(not s["ghost_args"], "unexpected demo ghost arguments")

            def resume(result, continuation):
                after = locals_.copy()
                if s["dst"] is not None:
                    after[s["dst"]] = result
                return visit(p, stmts, after, continuation)

            return call(f, args, resume)
        elif k == "Drop" and not s["place"]["proj"]:
            locals_.pop(s["place"]["local"])
        elif k == "Return":
            return call(None, value(s["value"]), None)
        else:
            raise ValueError(f"unexpected demo instruction {k}")
    raise ValueError("missing demo return")


def seq(value):
    return "data.val" if value is HIT else str(list(value))


def boolean(value):
    require(type(value) is bool, "expected Boolean reply")
    return str(value).lower()


def show(p, expect, answer):
    # Keep a symbolic, arbitrary hit payload throughout the hit arm.
    def continuation(read, printed):
        def call(f, args, resume):
            if f is None:
                require(read, "show returned without a read")
                return f"({boolean(args)}, {' ++ '.join(printed) or '[]'})"
            if name(f) == "kvstore::get":
                require(args == [STORE, KEY] and not read, "wrong lookup arguments or repeated read")
                return resume(answer, continuation(True, printed))
            if name(f) == "main::same_bytes":
                require(len(args) == 2 and args[0] is HIT, "unexpected comparison data")
                yes, no = resume(True, call), resume(False, call)
                return f"(if sameBytes data.val {seq(args[1])} = some true then {yes} else {no})"
            kind = f["intrinsic"]
            if kind == "Println" and not args:
                text = "[10]"
            elif kind in ("PrintStr", "PrintBytes") and len(args) == 1:
                text = seq(args[0])
            else:
                raise ValueError(f"unmodelled display call {name(f)}")
            return resume(None, continuation(read, [*printed, text]))
        return call
    return visit(p, function(p, "main::show")["body"], {0: STORE, 1: KEY, 2: expect}, continuation(False, []))


def main(p, *, stateful=False):
    # Explore both result arms of put and all three outcomes of delete
    # and undo. Combining two continuations requires exact equality.
    def continuation(writes, reads, created):
        def call(f, args, resume):
            if f is None:
                require(type(args) is int, "expected a byte exit code")
                return f"(stop {args})"
            item = name(f)
            if item == "kvstore::new" and not args and not created:
                start = "start" if stateful else "record .create []"
                return f"({start} {resume(STORE, continuation(0, 0, True))})"
            require(created and args[0] is STORE, "incorrect demo store")
            if item == "kvstore::put":
                _, key, data = args
                op = f"(.put {seq(key)} {seq(data)})"
                vote = f"(x.{('first', 'second')[writes]}, [])"
                after = continuation(writes + 1, reads, created)
                yes, no = resume((0, None), after), resume((1, None), after)
            elif item == "main::show":
                _, key, expect = args
                op = f"(.read {seq(key)} {boolean(expect)})" if stateful else f"(.read {seq(key)})"
                vote = f"(display {boolean(expect)} x.{('before', 'during', 'after')[reads]})"
                after = continuation(writes, reads + 1, created)
                yes, no = resume(True, after), resume(False, after)
            elif item in ("kvstore::delete", "kvstore::undo"):
                if item == "kvstore::delete":
                    _, key = args
                    op, reply = f"(.erase {seq(key)})", "deleted"
                else:
                    require(len(args) == 1, "unexpected undo arguments")
                    op, reply = ".undo", "restored"
                vote = f"(decide (x.{reply} = some true), [])"
                yes, no = resume((0, True), call), resume((0, False), call)
                require(resume((1, None), call) == no, "error and false branches differ")
            else:
                raise ValueError(f"unmodelled demo call {item}")
            if stateful:
                return f"(step {op}\n    {yes} {no})"
            return f"(branch {op} {vote}\n    {yes} {no})"
        return call
    return visit(p, p["fns"][p["entry"]]["body"], {}, continuation(0, 0, False))


def project(p):
    entry = function(p, "main::main")
    require(p["fns"][p["entry"]] is entry and not entry["params"] and entry["ret"] == {"Int": "U8"},
            "changed entry")
    display = function(p, "main::show")
    require(display["params"] == [dict(mode=m, local=i) for i, m in enumerate(("Ref", "Ref", "Value"))]
            and display["ret"] == "Bool" and [x["ty"] for x in display["locals"][:3]] ==
            [function(p, "kvstore::new")["ret"], {"Slice": {"Int": "U8"}}, "Bool"], "changed show bindings")
    payloads = dict(get={"Option": {"Vec": {"Int": "U8"}}}, put="Unit", delete="Bool", undo="Bool")
    for op, payload in payloads.items():
        f = function(p, "kvstore::" + op)
        ty = p["types"][f["ret"]["Enum"]]["Enum"]
        ok, err = ty["payloads"]
        error, = err
        require(ty["variants"] == ["Ok", "Err"] and ty["origin"] == "Instance" and ok == [payload]
                and name(p["types"][error["Struct"]]["Struct"]) == "prelude::AllocError",
                "unexpected result type")
    comparison(p)
    arms = []
    for want in (False, True):
        for pattern, reply in ((".hit data", (0, (1, HIT))), (".miss", (0, (0, None))), (".error", (1, None))):
            arms.append(f"  | {boolean(want)}, {pattern} => {show(p, want, reply)}")
    return "\n".join(arms), main(p)


def controls(p):
    for path, replacement in [
        (("head", 0, "kind", "Let", "rv", "Binary", "op"), "Le"),
        (("body", 3, "kind", "BoundsCheck", "index", "Copy"), 8),
        (("body", 6, "kind", "Let", "rv", "Load", "local"), 0),
        (("body", 8, "kind", "If", "then_block", 0, "kind", "Return", "value", "Const", "Bool"), True),
    ]:
        altered = deepcopy(p)
        node = function(altered, "main::same_bytes")["body"][8]["kind"]["While"]
        for k in path[:-1]:
            node = node[k]
        node[path[-1]] = replacement
        try:
            comparison(altered)
        except ValueError as error:
            if str(error) == "changed comparison Core":
                continue
            raise
        raise ValueError(f"accepted changed comparison at {path}")

    # Reproject two plausible regressions and require concrete Lean counterexamples.
    altered = deepcopy(p)
    branch = function(altered, "main::show")["body"][4]["kind"]["If"]
    error = branch["else_block"][-1]["kind"]["If"]["else_block"][-1]
    error["kind"]["Let"]["rv"]["Use"]["Const"]["Bool"] = True
    arms, _ = project(altered)
    altered = deepcopy(p)
    condition, = (s for s in function(altered, "main::main")["body"] if s["site"] == 30)
    condition["kind"]["Let"]["rv"] = {"Use": {"Const": {"Bool": False}}}
    _, ignored = project(altered)
    return arms, ignored


def validate_traces(work):
    def run(n, text):
        return dict(fail_at=n, allocations=n or 28, stdout=list(text), stderr=[], status=int(n is not None))

    core = tagged("core", (work / "core.json").read_bytes())
    runs = [run(None, b"green\n-\ngreen\n")]
    for last, output in [(15, b""), (17, b"out of memory\n"), (20, b"green\n"),
                         (21, b"green\nout of memory\n"), (26, b"green\n-\n"),
                         (28, b"green\n-\nout of memory\n")]:
        runs.extend(run(n, output) for n in range(len(runs), last + 1))
    series = dict(core=core, runs=runs)
    observed = json.loads((work / "traces.json").read_bytes())
    require(canonical(observed) == canonical(series), "unexpected Core allocation traces")
    observed["generated_c"] = tagged("generated-c", (work / "process.c").read_bytes())
    return canonical(observed)


def check(work, env):
    traces = validate_traces(work)
    program = json.loads((work / "core.json").read_bytes())
    display, entry = project(program)
    wrong, ignored = controls(program)
    template = Path(__file__).with_name("DemoExecution.lean.inc").read_text(encoding="utf-8")
    for key, body in dict(display=display, entry=entry, wrong=wrong, ignored=ignored).items():
        require(template.count(f"@{key}@") == 1, f"missing or repeated {key} projection")
        template = template.replace(f"@{key}@", body)
    prove_module(work, "DemoExecution", "", template, env)
    print("Checked the comparison loop, all caller paths and 29 Core traces. "
          "Rejected four changed loops and confirmed two caller counterexamples.", flush=True)
    return traces
