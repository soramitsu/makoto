"""Project read-only Core dataflow, Result payloads and reservation traces.

This is a closed interpreter for three validated functions. Each name in
the environment describes a provenance or an expression built here. No
source text, identifiers or literals are spliced into the Lean proof.
"""
from copy import deepcopy
import json
from pathlib import Path

from linked_goals import prove_module

GET = "kvstore::get"
KEY = "string::string::String::try_from"
VALUE = "collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone"
BUCKET = "collections::bucket"
FIND = "collections::find"
U8 = {"Int": "U8"}
INDEX = {"Int": "Usize"}
BUCKET_EXPR = "(table.bucket input)"
FIND_EXPR = f"(table.find {BUCKET_EXPR} input)"
PAYLOAD = f"(table.bytes {BUCKET_EXPR} i)"


def name(f):
    return f["name"]["module"] + "::" + f["name"]["name"]


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def original(program):
    """Check what the field numbers, call arguments and constructor tags denote."""
    def definition(ty, kind):
        index = ty[kind]
        return program["types"][index]["Refine" if kind == "Refined" else kind]

    def field(ty, index, label):
        f = definition(ty, "Struct")["fields"][index]
        require(f["name"] == label, f"expected field {label}")
        return f["ty"]

    functions = {}
    for item in (GET, KEY, VALUE, BUCKET, FIND):
        fn, = [f for f in program["fns"] if name(f) == item]
        effects = [] if item in (BUCKET, FIND) else ["Alloc"]
        require(fn["intrinsic"] is None and fn["body"] and fn["effects"] == effects,
                f"unexpected implementation for {item}")
        functions[item] = fn

    get, key, value = (functions[item] for item in (GET, KEY, VALUE))
    store = get["locals"][0]["ty"]
    table = field(definition(store, "Refined")["base"], 0, "map")
    chain, _ = field(table, 0, "buckets")["Array"]
    entry = chain["Vec"]
    string = field(entry, 0, "0")
    vector = {"Vec": U8}
    require(field(string, 0, "storage") == field(entry, 1, "1") == vector, "unexpected byte storage")
    error = definition(get["ret"], "Enum")["payloads"][1][0]
    err = definition(error, "Struct")
    require(name(err) == "prelude::AllocError" and not err["fields"], "expected AllocError")
    require(get["ret"] == value["ret"], "get must forward the lookup Result")
    for fn, ok in ((key, string), (value, {"Option": vector})):
        result = definition(fn["ret"], "Enum")
        require(result["origin"] == "Instance" and result["variants"] == ["Ok", "Err"]
                and result["payloads"] == [[ok], [error]], "unexpected Result representation")

    for item, types in ((GET, [store, {"Slice": U8}]), (KEY, [{"Slice": U8}]),
                        (VALUE, [table, string]), (BUCKET, [string]), (FIND, [chain, string])):
        fn = functions[item]
        require(fn["params"] == [{"mode": "Ref", "local": i} for i in range(len(types))]
                and [x["ty"] for x in fn["locals"][:len(types)]] == types, f"wrong parameters for {item}")
    require(functions[BUCKET]["ret"] == INDEX and functions[FIND]["ret"] == {"Option": INDEX},
            "unexpected search result types")
    return functions


# BoundsCheck produces a checked index for one particular base place. Follow
# both chains of checks, for the requested length and for the later copy.
FIELDS = {("store", 0): "table", ("table", 0): "buckets", ("entry", 1): "payload"}
INDICES = {"buckets": ("bucket", "chain"), "chain": ("index", "entry")}


def project(program):
    functions = original(program)
    payloads = {item: program["types"][functions[item]["ret"]["Enum"]]["Enum"]["payloads"]
                for item in (KEY, VALUE, GET)}

    def emit(item, block, facts, trace):
        def operand(op):
            (kind, local), = op.items()
            require(kind in ("Copy", "Move") and local in facts, "expected a tracked local operand")
            return facts.pop(local) if kind == "Move" else facts[local]

        def place(p):
            root = facts[p["local"]]
            for step in p["proj"]:
                if "Field" in step:
                    require((root, step["Field"]) in FIELDS, "wrong read field")
                    root = FIELDS[root, step["Field"]]
                else:
                    require(root in INDICES, "unexpected indexed place")
                    index, result = INDICES[root]
                    require(facts[step["Index"]] == ("checked", root, index), "wrong checked index")
                    root = result
            return root

        def shared(arg):
            require("Shared" in arg, "expected a shared read argument")
            return place(arg["Shared"])

        def expression(rv):
            if rv == "None":
                return "none"
            if "Use" in rv:
                return operand(rv["Use"])
            if "Len" in rv:
                return ("length", place(rv["Len"]))
            if "Unary" in rv and rv["Unary"]["op"] == "Not":
                op, term = operand(rv["Unary"]["arg"])
                require(op == "bool", "expected a Boolean guard")
                return ("bool", f"(!{term})")
            if "Struct" in rv:
                s = rv["Struct"]
                typ = [{"Struct": s["ty"]}]
                ok, err = payloads[item]
                if typ == err and not s["fields"]:
                    return "error"
                require(item == KEY and typ == ok and [operand(x) for x in s["fields"]] == ["filled"],
                        "String does not contain the copied key")
                return "owned"
            if "Some" in rv:
                require(item == VALUE and operand(rv["Some"]) == "filled", "wrong returned vector")
                return f"(some {PAYLOAD})"
            if "Variant" in rv:
                v = rv["Variant"]
                require({"Enum": v["ty"]} == functions[item]["ret"], "wrong Result type")
                field, = v["fields"]
                payload = operand(field)
                if v["index"] == 1:
                    require(payload == "error", "expected the allocation error")
                    return ("result", "(.error ())")
                allowed = ("owned",) if item == KEY else ("none", f"(some {PAYLOAD})")
                require(v["index"] == 0 and payload in allowed, "unexpected Ok payload")
                return ("result", "(.ok input)" if item == KEY else f"(.ok {payload})")
            raise ValueError(f"unsupported read expression {rv}")

        for pc, stmt in enumerate(block):
            (kind, s), = stmt["kind"].items()
            if kind == "Ghost":
                continue
            if kind == "BoundsCheck":
                facts[s["dst"]] = ("checked", place(s["place"]), operand(s["index"]))
            elif kind == "Drop":
                require(not s["place"]["proj"], "unexpected projected drop")
                facts.pop(s["place"]["local"])
            elif kind == "Let":
                facts[s["dst"]] = expression(s["rv"])
            elif kind == "Call":
                called = program["fns"][s["callee"]["Fn"]]
                callee, dst, args = name(called), s["dst"], s["args"]
                heap = (called["intrinsic"] or {}).get("Heap")
                if heap == "VecNew" and item in (KEY, VALUE):
                    require(not args and called["ret"] == {"Vec": U8}, "expected a fresh byte vector")
                    facts[dst] = "empty"
                elif heap in ("VecTryReserve", "VecExtendFromSlice") and item in (KEY, VALUE):
                    target, arg = args
                    require("Mut" in target and not target["Mut"]["proj"], "expected a local copy destination")
                    local = target["Mut"]["local"]
                    source = "input" if item == KEY else "payload"
                    if heap == "VecTryReserve":
                        require(facts[local] == "empty", "reservation must target a fresh vector")
                        require(operand(arg["Value"]) == ("length", source), "wrong reservation length")
                        stage = "key" if item == KEY else "value"
                        data = "input" if item == KEY else PAYLOAD
                        facts[local] = "reserved"
                        facts[dst] = ("bool", stage)
                        trace += f" ++ [.{stage} {data}.length {stage}]"
                    else:
                        require(dst is None and facts[local] == "reserved" and shared(arg) == source,
                                "copy must use the reserved vector and the measured bytes")
                        facts[local] = "filled"
                elif callee in (KEY, VALUE) and item == GET:
                    expected = ["input"] if callee == KEY else ["table", "converted"]
                    require(list(map(shared, args)) == expected, "wrong read argument")
                    call = "copyKey input key" if callee == KEY else "copyValue table converted value"
                    facts[dst] = ("conversion" if callee == KEY else "result", f"({call}).1")
                    trace += f" ++ ({call}).2"
                elif callee == BUCKET and item == VALUE:
                    require(list(map(shared, args)) == ["input"], "wrong hash key")
                    facts[dst] = "bucket"
                elif callee == FIND and item == VALUE:
                    require(list(map(shared, args)) == ["chain", "input"], "wrong search arguments")
                    facts[dst] = "search"
                    trace += f" ++ [.find {BUCKET_EXPR} input {FIND_EXPR}]"
                else:
                    raise ValueError(f"unmodelled read call {callee}")
            elif kind in ("If", "Switch"):
                def branch(body, bindings=None):
                    return emit(item, body + block[pc + 1:], facts | (bindings or {}), trace)

                if kind == "If":
                    tag, cond = operand(s["cond"])
                    require(tag == "bool", "expected a reservation test")
                    return f"(if {cond} then {branch(s['then_block'])} else {branch(s['else_block'])})"
                scrutinee = operand(s["scrutinee"])
                yes, no = s["arms"]
                a, b = yes["pattern"], no["pattern"]
                if item == GET:
                    tag, result = scrutinee
                    require(tag == "conversion" and a["Bind"]["variant"] == 0 and b["Bind"]["variant"] == 1,
                            "wrong key conversion arms")
                    x, = a["Bind"]["binds"]
                    y, = b["Bind"]["binds"]
                    lhs = branch(yes["body"], {x: "converted"})
                    rhs = branch(no["body"], {y: "error"})
                    return f"(match {result} with | .ok converted => {lhs} | .error _ => {rhs})"
                require(item == VALUE and scrutinee == "search" and "Some" in a and b == "None",
                        "wrong search arms")
                lhs = branch(yes["body"], {a["Some"]: "index"})
                return f"(match {FIND_EXPR} with | some i => {lhs} | none => {branch(no['body'])})"
            elif kind == "Return":
                tag, result = operand(s["value"])
                require(tag == "result", "wrong read return")
                return f"({result}, {trace})"
            else:
                raise ValueError(f"unsupported read statement {kind}")
        raise ValueError("missing read return")

    return [emit(item, functions[item]["body"], dict(enumerate(params)), "[]")
            for item, params in ((KEY, ["input"]), (VALUE, ["table", "input"]), (GET, ["store", "input"]))]


def controls(program):
    # These changes exercise the dataflow projection on copies of the
    # observer output. The production Core validator runs on the original.
    def edit(item):
        changed = dict(program, fns=[deepcopy(f) if name(f) == item else f for f in program["fns"]])
        block = original(changed)[item]["body"]
        if item == VALUE:
            switch, = [s["kind"]["Switch"] for s in block if "Switch" in s["kind"]]
            block = switch["arms"][0]["body"]
        return changed, [s["kind"] for s in block]

    def call(block, callee):
        target, = [s["Call"] for s in block if "Call" in s
                   and name(program["fns"][s["Call"]["callee"]["Fn"]]) == callee]
        return target["args"]

    def reject(changed, reason):
        try:
            project(changed)
        except ValueError as exc:
            if str(exc) != reason:
                raise
        else:
            raise ValueError(f"projection accepted a mutation expecting {reason}")

    changed, block = edit(GET)
    call(block, KEY)[0] = {"Const": 0}
    reject(changed, "expected a shared read argument")
    changed, block = edit(GET)
    call(block, VALUE).reverse()
    reject(changed, "wrong read argument")

    inverted = []
    for item, position in ((KEY, 0), (VALUE, 1)):
        changed, block = edit(item)
        reserve = call(block, "@builtin::vec_try_reserve<u8>")
        reserve[1] = {"Value": {"Const": {"Int": {"ty": "Usize", "value": "1"}}}}
        reject(changed, "expected a tracked local operand")

        changed, block = edit(item)
        call(block, "@builtin::vec_extend_from_slice<u8>")[1] = {"Const": 0}
        reject(changed, "expected a shared read argument")

        changed, block = edit(item)
        guard, = [s["Let"] for s in block if "Unary" in s.get("Let", {}).get("rv", {})]
        guard["rv"] = {"Use": guard["rv"]["Unary"]["arg"]}
        inverted.append(project(changed)[position])

    # The bucket number and the hit index have the same type. Substitute
    # the former at either the length read or the copy, independently.
    for offset in (1, 3):
        changed, block = edit(VALUE)
        bounds = [s["BoundsCheck"] for s in block if "BoundsCheck" in s]
        bounds[offset]["index"] = bounds[offset - 1]["index"]
        reject(changed, "wrong checked index")

    # Change only the hit payload to None. Its outer Result tag is still
    # Ok, and all reservation outcomes and the search trace are unchanged.
    changed, block = edit(VALUE)
    hit, = [s["Let"] for s in block if "Some" in s.get("Let", {}).get("rv", {})]
    hit["rv"] = "None"
    return [*inverted, project(changed)[1]]


def check(work, env):
    program = json.loads((work / "core.json").read_bytes())
    template = Path(__file__).with_name("GetAllocation.lean.inc").read_text(encoding="utf-8")
    slots = ("copyKey", "copyValue", "read", "badKey", "badValue", "falseMiss")
    for slot, term in zip(slots, project(program) + controls(program), strict=True):
        require(template.count(f"@{slot}@") == 1, f"missing or duplicate {slot} projection")
        template = template.replace(f"@{slot}@", term)
    prove_module(work, "GetAllocation", "", template, env)
    print("Checked get, both measured copies, selected bytes and reservation traces. "
          "Rejected eight dataflow changes and distinguished two inverted guards and a false miss.", flush=True)
