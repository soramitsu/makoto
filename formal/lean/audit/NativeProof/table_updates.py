"""Match the table update model to the linked store's validated Core.

Compare the executable blocks, including ownership transfers and early
returns. Drop sites, spans and proof-only statements. Ghost arguments are
checked for arity here and their obligations by the linked goal audit.
"""
from copy import deepcopy

from get_allocation import BUCKET, FIND, INDEX, U8, VALUE, name, original, require
from receipt_identity import canonical

MAP = VALUE.rsplit("::", 1)[0]
NEW, INSERT, REMOVE = (MAP + "::" + op for op in ("new", "try_insert", "remove"))
PUSH, APPEND, SET, REPLACE, ERASE = (
    "collections::" + op for op in
    ("append_entry", "append_selected", "set_value", "replace_selected", "erase_selected")
)


def executable(block):
    result = []
    for stmt in block:
        (kind, data), = stmt["kind"].items()
        if kind == "Ghost":
            continue
        if kind == "Call":
            require(type(data["ghost_args"]) is list, "expected a list of ghost arguments")
            data = dict(data, ghost_args=len(data["ghost_args"]))
        if kind == "If":
            data = dict(data, then_block=executable(data["then_block"]), else_block=executable(data["else_block"]))
        if kind == "Switch":
            data = dict(data, arms=[dict(a, body=executable(a["body"])) for a in data["arms"]])
        result.append({kind: data})
    return result


def check_bodies(program):
    reads = original(program)
    table = reads[VALUE]["locals"][0]["ty"]
    string = reads[BUCKET]["locals"][0]["ty"]
    chain = reads[FIND]["locals"][0]["ty"]
    entry, vector = chain["Vec"], {"Vec": U8}
    result = reads[VALUE]["ret"]
    error = program["types"][result["Enum"]]["Enum"]["payloads"][1][0]
    require(program["types"][table["Struct"]]["Struct"]["fields"] ==
            [dict(name="buckets", ty={"Array": [chain, 4]})], "expected four table buckets")
    ids = {}
    for item in (BUCKET, FIND, NEW, INSERT, REMOVE, PUSH, APPEND, SET, REPLACE, ERASE):
        ids[item], = (i for i, fn in enumerate(program["fns"]) if name(fn) == item)
    unit_result = program["fns"][ids[PUSH]]["ret"]
    unit = program["types"][unit_result["Enum"]]["Enum"]
    require(unit["origin"] == "Instance" and unit["variants"] == ["Ok", "Err"]
            and unit["payloads"] == [["Unit"], [error]], "unexpected append Result")

    def signature(fn, params, ret, alloc):
        bindings = [dict(local=i, mode=mode) for i, (mode, _) in enumerate(params)]
        return (fn["params"] == bindings and fn["ret"] == ret and fn["effects"] == (["Alloc"] if alloc else [])
                and [x["ty"] for x in fn["locals"][:len(params)]] == [ty for _, ty in params])

    def heap(label, op, params, ret, alloc=False):
        ids[label], = (i for i, fn in enumerate(program["fns"])
                       if fn["intrinsic"] == {"Heap": op} and fn["body"] is None
                       and signature(fn, params, ret, alloc))

    def body(item, params, ret, expected, alloc=False):
        fn = program["fns"][ids[item]]
        require(fn["intrinsic"] is None and signature(fn, params, ret, alloc), f"changed signature in {item}")
        require(canonical(executable(fn["body"])) == canonical(expected), f"changed update body in {item}")

    def place(i, *proj):
        return dict(local=i, proj=list(proj))

    def mut(i, *proj):
        return {"Mut": place(i, *proj)}

    def ref(i, *proj):
        return {"Shared": place(i, *proj)}

    def copy(i):
        return {"Copy": i}

    def move(i):
        return {"Move": i}

    def value(op):
        return {"Value": op}

    def call(i, item, *args):
        ghosts = 2 if item in (APPEND, SET, REPLACE, ERASE) else 0
        return {"Call": dict(dst=i, callee={"Fn": ids[item]}, args=list(args), ghost_args=ghosts)}

    def let(i, rv):
        return {"Let": dict(dst=i, rv=rv)}

    def bind(i, op):
        return let(i, {"Use": op})

    def variant(i, ty, index, op):
        return let(i, {"Variant": dict(ty=ty["Enum"], index=index, fields=[op])})

    def ret(op):
        return {"Return": dict(value=op)}

    def switch(i, *arms):
        return {"Switch": dict(scrutinee=copy(i), arms=[dict(pattern=p, body=b) for p, b in arms])}

    def bounds(i, index, *proj):
        return {"BoundsCheck": dict(dst=i, index=copy(index), place=place(0, *proj))}

    def failure(start, ty, drop):
        # A refused append drops the unconsumed entry. The caller has
        # already moved the entry and must propagate the error directly.
        err, out = start + 1, start + 2
        block = [let(err, {"Struct": dict(ty=error["Struct"], fields=[])}), variant(out, ty, 1, copy(err))]
        if drop:
            block.append({"Drop": dict(place=place(1))})
        block.append(ret(copy(out) if drop else move(out)))
        return [let(start, {"Unary": dict(op="Not", arg=copy(start - 1))}),
                {"If": dict(cond=copy(start), then_block=block, else_block=[])}]

    chain_mut, idx, payload = ("RefMut", chain), ("Value", INDEX), ("Value", vector)
    incoming = ("Value", entry)
    table_ghosts = [("Ghost", {"Seq": chain}), ("Ghost", "MathInt")]
    heap("empty", "VecNew", [], chain)
    heap("bytes", "VecNew", [], vector)
    heap("reserve", "VecTryReserve", [chain_mut, idx], "Bool", alloc=True)
    heap("push", "VecPush", [chain_mut, incoming], "Unit")
    heap("remove", "VecRemove", [chain_mut, idx], entry)
    heap("swap", "MemReplace", [("RefMut", vector), payload], vector)

    body(NEW, [], table, [
        *(call(i, "empty") for i in range(4)),
        let(4, {"Array": [move(i) for i in range(4)]}),
        let(5, {"Struct": dict(ty=table["Struct"], fields=[move(4)])}), ret(move(5))])
    one = {"Const": {"Int": dict(ty="Usize", value="1")}}
    body(PUSH, [chain_mut, incoming], unit_result, [
        call(2, "reserve", mut(0), value(one)), bind(3, copy(2)), *failure(4, unit_result, drop=True),
        call(None, "push", mut(0), value(move(1))),
        variant(7, unit_result, 0, {"Const": "Unit"}), ret(copy(7))], alloc=True)
    body(APPEND, [chain_mut, incoming, *table_ghosts], "Bool", [
        call(4, PUSH, mut(0), value(move(1))), bind(5, copy(4)),
        switch(5, *[({"Bind": dict(variant=tag, binds=[None])}, [ret({"Const": {"Bool": ok}})])
                    for tag, ok in ((1, False), (0, True))])], alloc=True)
    data = {"Field": 1}
    body(SET, [("RefMut", entry), payload, ("Ghost", {"Seq": entry}), ("Ghost", "MathInt")], vector, [
        call(4, "swap", mut(0, data), value(move(1))), bind(5, move(4)), ret(move(5))])
    body(REPLACE, [chain_mut, idx, payload, *table_ghosts], vector, [
        bounds(5, 1), call(6, SET, mut(0, {"Index": 5}), value(move(2))), bind(7, move(6)), ret(move(7))])
    body(ERASE, [chain_mut, idx, *table_ghosts], entry, [
        call(4, "remove", mut(0), value(copy(1))), bind(5, move(4)), ret(move(5))])

    buckets = {"Field": 0}

    def search(i):
        return [call(i, BUCKET, ref(1)), bind(i + 1, copy(i)), bounds(i + 2, i + 1, buckets),
                call(i + 3, FIND, ref(0, buckets, {"Index": i + 2}), ref(1))]

    # The hit arm passes the matched index, distinct from the bucket index.
    replace = [bounds(9, 4, buckets), call(10, REPLACE, mut(0, buckets, {"Index": 9}), value(copy(8)), value(move(2))),
               bind(11, move(10)), let(12, {"Some": move(11)}), variant(13, result, 0, move(12)),
               bind(7, move(13)), {"Drop": dict(place=place(1))}]
    append = [bounds(14, 4, buckets), let(15, {"Struct": dict(ty=entry["Struct"], fields=[move(1), move(2)])}),
              call(16, APPEND, mut(0, buckets, {"Index": 14}), value(move(15))), bind(17, copy(16)),
              *failure(18, result, drop=False), let(21, "None"), variant(22, result, 0, move(21)), bind(7, move(22))]
    body(INSERT, [("RefMut", table), ("Value", string), payload], result, [
        *search(3), switch(6, ({"Some": 8}, replace), ("None", append)), ret(move(7))], alloc=True)
    erase = [bounds(8, 3, buckets), call(9, ERASE, mut(0, buckets, {"Index": 8}), value(copy(7))),
             bind(10, move(9)), call(11, "bytes"), bind(12, move(11)), call(13, "swap", mut(10, data), value(move(12))),
             bind(14, move(13)), let(15, {"Some": move(14)}), {"Drop": dict(place=place(10))}, bind(6, move(15))]
    body(REMOVE, [("RefMut", table), ("Ref", string)], {"Option": vector}, [
        *search(2), switch(5, ({"Some": 7}, erase), ("None", [let(6, "None")])), ret(move(6))])


def check_inputs(program):
    check_bodies(program)
    zero = {"Const": {"Int": dict(ty="Usize", value="0")}}
    changes = [
        (NEW, (4, "Let", "rv", "Array", 3, "Move"), 0),
        (PUSH, (0, "Call", "args", 1, "Value", "Const", "Int", "value"), "2"),
        (APPEND, (2, "Switch", "arms", 0, "body", 0, "Return", "value", "Const", "Bool"), True),
        (SET, (0, "Call", "args", 0, "Mut", "proj", 0, "Field"), 0),
        (REPLACE, (0, "BoundsCheck", "index"), zero),
        (ERASE, (0, "Call", "args", 1, "Value"), zero),
        (INSERT, (4, "Switch", "arms", 0, "body", 1, "Call", "args", 1, "Value", "Copy"), 4),
        (INSERT, (4, "Switch", "arms", 1, "body", 5, "If", "cond", "Copy"), 17),
        (REMOVE, (4, "Switch", "arms", 0, "body", 1, "Call", "args", 1, "Value", "Copy"), 3),
    ]
    for item, path, replacement in changes:
        functions = program["fns"].copy()
        i, = (i for i, fn in enumerate(functions) if name(fn) == item)
        functions[i] = deepcopy(functions[i])
        node = functions[i]["body"]
        for step in path[:-1]:
            if isinstance(node, list) and node and isinstance(node[0], dict) and "kind" in node[0]:
                node = [s["kind"] for s in node if "Ghost" not in s["kind"]]
            node = node[step]
        require(node[path[-1]] != replacement, f"unchanged control in {item}")
        node[path[-1]] = replacement
        try:
            check_bodies(dict(program, fns=functions))
        except ValueError as err:
            if str(err) == f"changed update body in {item}":
                continue
            raise
        raise ValueError(f"accepted changed update in {item}")
    return len(changes)
