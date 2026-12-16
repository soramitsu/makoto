"""Check the executable store operations used in the history and retry model.

Match complete blocks of validated Core, retaining moves, drops, the exact
early-return paths and every argument. Resolve function and type IDs from the
declarations. The linked proof audit handles specifications, ghost statements
and loop invariants. The companion table and get checks cover the table calls.
"""
from copy import deepcopy

from get_allocation import GET, INDEX, KEY, U8, VALUE, name, original, require
from receipt_identity import canonical
from table_updates import INSERT, NEW, REMOVE, executable

CREATE, PUT, DELETE, UNDO, PUSH, COPY, DEPTH, LINK, RESTORE = (
    "kvstore::" + op for op in ("new", "put", "delete", "undo", "push_byte",
                                "copy_bytes", "next_depth", "push_node", "restore_into")
)
CLONE = "string::string::String::try_clone"


def statements(block):
    code = executable(block)
    for stmt in code:
        if "While" in stmt:
            loop = stmt["While"]
            stmt["While"] = dict(loop, body=executable(loop["body"]), head=executable(loop["head"]))
            del stmt["While"]["invariants"], stmt["While"]["decreases"]
    return code


def check_bodies(program):
    reads = original(program)
    functions, types = program["fns"], program["types"]
    store = reads[GET]["locals"][0]["ty"]
    table = reads[VALUE]["locals"][0]["ty"]
    string = reads[KEY]["ret"]
    read = reads[VALUE]["ret"]
    key = types[string["Enum"]]["Enum"]["payloads"][0][0]
    error = types[read["Enum"]]["Enum"]["payloads"][1][0]
    index, depth = {"Int": "U32"}, {"Int": "U64"}
    vector, view = {"Vec": U8}, {"Slice": U8}
    previous = {"Option": vector}

    def record(ty, label):
        refined = types[ty["Refined"]]["Refine"]
        fields = types[refined["base"]["Struct"]]["Struct"]
        require(name(refined) == "kvstore::" + label and fields["copy"] is False,
                f"expected owned {label}")
        return refined["base"], fields["fields"]

    raw_store, fields = record(store, "Store")
    stack = fields[1]["ty"]
    box = stack["Option"]
    node = box["Box"]
    raw_node, parts = record(node, "UndoNode")
    require(fields == [dict(name="map", ty=table), dict(name="undo", ty=stack)]
            and parts == [dict(name="key", ty=key), dict(name="prev", ty=previous),
                          dict(name="rest", ty=stack), dict(name="depth", ty=depth)],
            "changed history representation")

    def result(ok):
        i, = (i for i, t in enumerate(types) if "Enum" in t and t["Enum"]["origin"] == "Instance"
              and t["Enum"]["variants"] == ["Ok", "Err"] and t["Enum"]["payloads"] == [[ok], [error]])
        return {"Enum": i}

    unit, flag, count, data = map(result, ("Unit", "Bool", depth, vector))
    ids = {}
    for item in (CREATE, PUT, DELETE, UNDO, PUSH, COPY, DEPTH, LINK, RESTORE, CLONE, KEY, VALUE,
                 NEW, INSERT, REMOVE):
        ids[item], = (i for i, f in enumerate(functions) if name(f) == item)

    def signature(f, params, ret, alloc):
        bindings = [dict(local=i, mode=mode) for i, (mode, _) in enumerate(params)]
        return (f["params"] == bindings and f["ret"] == ret and f["effects"] == (["Alloc"] if alloc else [])
                and [x["ty"] for x in f["locals"][:len(params)]] == [ty for _, ty in params])

    def heap(label, op, params, ret, alloc=False):
        ids[label], = (i for i, f in enumerate(functions) if f["intrinsic"] == {"Heap": op}
                       and f["body"] is None and signature(f, params, ret, alloc))

    def body(item, params, ret, locals_, expected, *, alloc=False, ghost=(), mutable=()):
        f = functions[ids[item]]
        require(f["intrinsic"] is None and signature(f, params, ret, alloc), f"changed signature in {item}")
        local_types = [ty for _, ty in params] + locals_
        actual = [(x["ty"], x["ghost"], x["mutable"]) for x in f["locals"]]
        require(actual == [(ty, i in ghost, i in mutable) for i, ty in enumerate(local_types)],
                f"changed history locals in {item}")
        require(canonical(statements(f["body"])) == canonical(expected), f"changed history body in {item}")

    def place(i, *path):
        return dict(local=i, proj=list(path))

    def ref(i, *path):
        return {"Shared": place(i, *path)}

    def mut(i, *path):
        return {"Mut": place(i, *path)}

    def value(op):
        return {"Value": op}

    def copy(i):
        return {"Copy": i}

    def move(i):
        return {"Move": i}

    def number(ty, n):
        return {"Const": {"Int": dict(ty=ty["Int"], value=str(n))}}

    def call(i, item, *args):
        return {"Call": dict(dst=i, callee={"Fn": ids[item]}, args=list(args), ghost_args=0)}

    def let(i, rv):
        return {"Let": dict(dst=i, rv=rv)}

    def use(i, op):
        return let(i, {"Use": op})

    def struct(i, ty, *args):
        return let(i, {"Struct": dict(ty=ty["Struct"], fields=list(args))})

    def variant(i, ty, tag, op):
        return let(i, {"Variant": dict(ty=ty["Enum"], index=tag, fields=[op])})

    def ret(op):
        return {"Return": dict(value=op)}

    def drop(i, *path):
        return {"Drop": dict(place=place(i, *path))}

    def replace(i, src, *path):
        return [drop(i, *path), {"Assign": dict(place=place(i, *path), src=move(src))}]

    def switch(op, *arms):
        return {"Switch": dict(scrutinee=op, arms=[dict(pattern=p, body=b) for p, b in arms])}

    def bind(tag, local):
        return {"Bind": dict(variant=tag, binds=[local])}

    def branch(i, yes, no=()):
        return {"If": dict(cond=copy(i), then_block=yes, else_block=list(no))}

    def check_some(i):
        return {"VariantCheck": dict(place=place(i), variant=1)}

    # A '?' consumes the result, cleans up owned locals on the error path
    # and binds only the success payload on the continuing path.
    def attempt(i, ty, *cleanup, take=move):
        return [use(i+1, take(i)), switch(take(i+1), (bind(0, i+2), []),
                (bind(1, i+3), [variant(i+4, ty, 1, copy(i+3)), *map(drop, cleanup), ret(copy(i+4))])),
                use(i+5, take(i+2))]

    def attempt_locals(ty, payload, ret_ty):
        return [ty, ty, payload, error, ret_ty, payload]

    def box_node(i, ty, *cleanup):
        fail = [struct(i+3, error), variant(i+4, ty, 1, copy(i+3)), *map(drop, cleanup), ret(copy(i+4))]
        return [call(i, "box", value(move(i-1))),
                switch(move(i), (bind(1, i+2), [use(i+1, move(i+2))]), ("None", fail)),
                use(i+5, move(i+1))]

    def take_map(i):
        return [call(i, NEW), call(i+1, "swap_map", mut(0, field0), value(move(i))), use(i+2, move(i+1))]

    unit_value = {"Const": "Unit"}
    yes, no = ({"Const": {"Bool": b}} for b in (True, False))
    field0, field1, tail, level = ({"Field": n} for n in range(4))
    payload = ({"Variant": 1}, field0)
    store_mut, map_mut, vec_mut = ("RefMut", store), ("RefMut", table), ("RefMut", vector)
    slice_ref = ("Ref", view)
    heap("box", "BoxTryNew", [("Value", node)], stack, alloc=True)
    heap("swap_map", "MemReplace", [map_mut, ("Value", table)], table)
    heap("swap_stack", "MemReplace", [("RefMut", stack), ("Value", stack)], stack)
    heap("new", "VecNew", [], vector)
    heap("extend", "VecExtendFromSlice", [vec_mut, slice_ref], "Unit")
    heap("reserve", "VecTryReserve", [vec_mut, ("Value", INDEX)], "Bool", alloc=True)
    heap("push", "VecPush", [vec_mut, ("Value", U8)], "Unit")

    body(CREATE, [], store, [table, stack, raw_store, store], [
        call(0, NEW), let(1, "None"), struct(2, raw_store, move(0), move(1)),
        let(3, {"Coerce": move(2)}), ret(move(3))])
    for item, source, path in ((KEY, view, ()), (CLONE, key, (field0,))):
        body(item, [("Ref", source)], string,
             [vector, vector, INDEX, "Bool", "Bool", "Bool", error, string, key, string], [
                 call(1, "new"), use(2, move(1)), let(3, {"Len": place(0, *path)}),
                 call(4, "reserve", mut(2), value(copy(3))), use(5, copy(4)),
                 let(6, {"Unary": dict(op="Not", arg=copy(5))}),
                 branch(6, [struct(7, error), variant(8, string, 1, copy(7)), drop(2), ret(move(8))]),
                 call(None, "extend", mut(2), ref(0, *path)), struct(9, key, move(2)),
                 variant(10, string, 0, move(9)), ret(move(10))], alloc=True, mutable=(2,))

    one = number(INDEX, 1)
    body(PUSH, [vec_mut, ("Value", U8)], unit, ["Bool", "Bool", "Bool", error, unit, unit], [
        call(2, "reserve", mut(0), value(one)), use(3, copy(2)), let(4, {"Unary": dict(op="Not", arg=copy(3))}),
        branch(4, [struct(5, error), variant(6, unit, 1, copy(5)), ret(copy(6))]),
        call(None, "push", mut(0), value(copy(1))), variant(7, unit, 0, unit_value), ret(copy(7))], alloc=True)
    loop = dict(head=[let(7, {"Binary": dict(op="Lt", lhs=copy(6), rhs=copy(5))})], cond=copy(7), body=[
        use(8, copy(6)), let(9, {"Binary": dict(op="Add", lhs=copy(6), rhs=one)}),
        {"Assign": dict(place=place(6), src=copy(9))}, {"BoundsCheck": dict(dst=12, index=copy(8), place=place(0))},
        let(13, {"Load": place(0, {"Index": 12})}), call(14, PUSH, mut(2), value(copy(13))), use(15, copy(14)),
        switch(copy(15), (bind(0, 16), []),
               (bind(1, 17), [variant(18, data, 1, copy(17)), drop(2), ret(move(18))]))])
    body(COPY, [slice_ref], data,
         [vector, vector, INDEX, INDEX, INDEX, INDEX, "Bool", INDEX, INDEX, {"Seq": U8}, {"Seq": U8},
          INDEX, U8, unit, unit, "Unit", error, data, data], [
              call(1, "new"), use(2, move(1)), use(3, number(INDEX, 0)), let(4, {"Len": place(0)}),
              use(5, copy(4)), use(6, copy(3)), {"While": loop}, variant(19, data, 0, move(2)), ret(move(19))],
         alloc=True, ghost=(10, 11), mutable=(2, 6))

    # The depth limit is tested before either key conversion.
    load_depth = {"Load": place(0, *payload, "Deref", level)}
    full = [struct(6, error), variant(5, count, 1, copy(6))]
    increment = [let(7, load_depth), let(8, {"Binary": dict(op="Add", lhs=copy(7), rhs=number(depth, 1))}),
                 variant(5, count, 0, copy(8))]
    present = [check_some(0), let(3, load_depth),
               let(4, {"Binary": dict(op="Eq", lhs=copy(3), rhs=number(depth, 2**64-1))}),
               branch(4, full, increment), use(1, copy(5))]
    body(DEPTH, [("Ref", stack)], count, [count, index, depth, "Bool", count, error, depth, depth], [
        let(2, {"Tag": place(0)}), switch(copy(2), ({"Int": "1"}, present),
                                        ("Wildcard", [variant(1, count, 0, number(depth, 0))])), ret(copy(1))])
    body(LINK, [store_mut, ("Value", box)], "Unit", [box, stack, stack, stack, stack], [
        use(2, move(1)), let(3, "None"), call(4, "swap_stack", mut(0, field1), value(move(3))),
        use(5, move(4)), *replace(2, 5, "Deref", tail), let(6, {"Some": move(2)}),
        *replace(0, 6, field1), ret(None)], mutable=(2,))

    def prepare(i, ty):
        return [call(i, DEPTH, ref(0, field1)), *attempt(i, ty, take=copy),
                call(i+6, KEY, ref(1)), *attempt(i+6, ty),
                call(i+12, KEY, ref(1)), *attempt(i+12, ty, i+11)]

    def prepared_locals(ty):
        return attempt_locals(count, depth, ty) + 2 * attempt_locals(string, key, ty)

    # Reinstall the map before inspecting insert's result. On refusal,
    # drop the pending box and return without linking it.
    failed = [check_some(47), let(49, {"Load": place(47, *payload)}),
              variant(50, unit, 1, copy(49)), drop(47), drop(42), ret(copy(50))]
    body(PUT, [store_mut, slice_ref, slice_ref], unit, [
        *prepared_locals(unit), *attempt_locals(data, vector, unit), read, *attempt_locals(read, previous, unit),
        stack, raw_node, node, stack, box, box, error, unit, box, table, table, table, read, read, index, error,
        unit, box, unit], [
            *prepare(3, unit), call(21, COPY, ref(2)), *attempt(21, unit, 20, 14),
            call(27, VALUE, ref(0, field0), ref(14)), use(28, move(27)), *attempt(28, unit, 26, 20, 14),
            let(34, "None"), struct(35, raw_node, move(20), move(33), move(34), copy(8)),
            let(36, {"Coerce": move(35)}), *box_node(37, unit, 26, 14), *take_map(43),
            call(46, INSERT, mut(45), value(move(14)), value(move(26))), use(47, move(46)),
            *replace(0, 45, field0), let(48, {"Tag": place(47)}),
            switch(copy(48), ({"Int": "0"}, []), ("Wildcard", failed)),
            call(None, LINK, mut(0), value(move(42))), variant(52, unit, 0, unit_value), drop(47), ret(copy(52))],
         alloc=True, ghost=(51,), mutable=(45,))

    # On a miss the deletion still records a node with an absent value.
    body(DELETE, [store_mut, slice_ref], flag, [
        *prepared_locals(flag), previous, stack, raw_node, node, stack, box, box, error, flag, box, table, table,
        table, previous, previous, "Bool", index, "Bool", box, flag], [
            *prepare(2, flag), let(20, "None"), let(21, "None"),
            struct(22, raw_node, move(19), move(20), move(21), copy(7)), let(23, {"Coerce": move(22)}),
            *box_node(24, flag, 13), *take_map(30), call(33, REMOVE, mut(32), ref(13)), use(34, move(33)),
            *replace(0, 32, field0), let(36, {"Tag": place(34)}),
            switch(copy(36), ({"Int": "1"}, [use(35, yes)]), ("Wildcard", [use(35, no)])), use(37, copy(35)),
            *replace(29, 34, "Deref", field1), call(None, LINK, mut(0), value(move(29))),
            variant(39, flag, 0, copy(37)), drop(13), ret(copy(39))],
         alloc=True, ghost=(38,), mutable=(29, 32))

    inserted = switch(copy(20), ({"Int": "0"}, [variant(19, unit, 0, unit_value)]), ("Wildcard", [
        check_some(18), let(21, {"Load": place(18, *payload)}), variant(19, unit, 1, copy(21))]))
    restore = [check_some(2), call(11, COPY, ref(2, *payload)), *attempt(11, unit, 8),
               call(17, INSERT, mut(0), value(move(8)), value(move(16))), use(18, move(17)),
               let(20, {"Tag": place(18)}), inserted, drop(18), use(9, copy(19))]
    remove = [call(22, REMOVE, mut(0), ref(8)), use(23, move(22)), variant(24, unit, 0, unit_value),
              drop(23), use(9, copy(24)), drop(8)]
    body(RESTORE, [map_mut, ("Ref", key), ("Ref", previous)], unit, [
        *attempt_locals(string, key, unit), unit, index, *attempt_locals(data, vector, unit),
        read, read, unit, index, error, previous, previous, unit], [
            call(3, CLONE, ref(1)), *attempt(3, unit), let(10, {"Tag": place(2)}),
            switch(copy(10), ({"Int": "1"}, restore), ("Wildcard", remove)), ret(copy(9))], alloc=True)

    # The failure branch restores the same box. Only success detaches
    # its tail, reinstalls the tail and drops the popped node.
    retry = [let(15, {"Some": move(7)}), *replace(0, 15, field1), variant(16, flag, 1, copy(14)), use(13, copy(16))]
    pop = [let(17, "None"), call(18, "swap_stack", mut(7, "Deref", tail), value(move(17))),
           *replace(0, 18, field1), variant(19, flag, 0, yes), use(13, copy(19)), drop(7)]
    unwind = [use(7, move(5)), *take_map(8),
              call(11, RESTORE, mut(10), ref(7, "Deref", field0), ref(7, "Deref", field1)),
              use(12, copy(11)), *replace(0, 10, field0),
              switch(copy(12), (bind(1, 14), retry), (bind(0, None), pop)), use(4, copy(13))]
    body(UNDO, [store_mut], flag, [
        stack, stack, stack, flag, box, box, box, table, table, table, unit, unit, flag, error, stack, flag,
        stack, stack, flag], [
            let(1, "None"), call(2, "swap_stack", mut(0, field1), value(move(1))), use(3, move(2)),
            switch(move(3), ("None", [variant(4, flag, 0, no)]), (bind(1, 5), unwind)), ret(copy(4))],
         alloc=True, ghost=(6,), mutable=(7, 10))


def check_inputs(program):
    check_bodies(program)

    def arm(i):
        return ("Switch", "arms", i, "body")

    # Paths index the executable statements only, even in nested blocks.
    some = (3, *arm(1))
    restore_result = (*some, 8)
    changes = [
        (CREATE, (2, "Let", "rv", "Struct", "fields", 0, "Move"), 1),
        (KEY, (7, "Call", "args", 1, "Shared", "local"), 2),
        (CLONE, (3, "Call", "args", 1, "Value"), {"Const": {"Int": dict(ty="Usize", value="0")}}),
        (PUSH, (0, "Call", "args", 1, "Value", "Const", "Int", "value"), "2"),
        (COPY, (6, "While", "body", 3, "BoundsCheck", "index", "Copy"), 6),
        (DEPTH, (1, *arm(0), 2, "Let", "rv", "Binary", "rhs", "Const", "Int", "value"), str(2**64-2)),
        (DEPTH, (1, *arm(0), 3, "If", "else_block", 1, "Let", "rv", "Binary", "op"), "Sub"),
        (LINK, (5, "Assign", "src", "Move"), 3),
        (PUT, (8, "Call", "args", 0, "Shared", "local"), 2),
        (PUT, (12, "Call", "args", 0, "Shared", "local"), 1),
        (PUT, (22, "Let", "rv", "Struct", "fields", 1, "Move"), 34),
        (PUT, (33, "Assign", "src", "Move"), 43),
        (PUT, (35, "Switch", "arms", 0, "pattern", "Int"), "1"),
        (PUT, (35, *arm(1), 4, "Drop", "place", "local"), 47),
        (DELETE, (27, *arm(1), 0, "Let", "rv", "Use", "Const", "Bool"), True),
        (DELETE, (30, "Assign", "src", "Move"), 20),
        (RESTORE, (5, "Switch", "arms", 0, "pattern", "Int"), "0"),
        (RESTORE, (5, *arm(0), 8, *arm(1), 2, "Let", "rv", "Variant", "index"), 0),
        (UNDO, (3, *arm(0), 0, "Let", "rv", "Variant", "fields", 0, "Const", "Bool"), True),
        (UNDO, (*some, 4, "Call", "args", 2, "Shared", "proj", 1, "Field"), 0),
        (UNDO, (*restore_result, *arm(0), 0, "Let", "rv"), "None"),
        (UNDO, (*restore_result, *arm(0), 3, "Let", "rv", "Variant", "index"), 0),
        (UNDO, (*restore_result, *arm(1), 3, "Assign", "src", "Move"), 17),
        (UNDO, (*restore_result, *arm(1), 6, "Drop", "place", "local"), 18),
    ]
    for item, path, replacement in changes:
        functions = program["fns"].copy()
        i, = (i for i, f in enumerate(functions) if name(f) == item)
        functions[i] = deepcopy(functions[i])
        node = functions[i]["body"]
        for step in path[:-1]:
            if isinstance(node, list) and node and isinstance(node[0], dict) and "kind" in node[0]:
                node = [s["kind"] for s in node if "Ghost" not in s["kind"]]
            node = node[step]
        require(node[path[-1]] != replacement, f"unchanged history control in {item}")
        node[path[-1]] = replacement
        try:
            check_bodies(dict(program, fns=functions))
        except ValueError as exc:
            if str(exc) == f"changed history body in {item}":
                continue
            raise
        raise ValueError(f"accepted changed history body in {item} at {path}")
    return len(changes)
