"""Typed projection of the validated put and delete Core blocks.

Resolve each call, projection and binding before erasing the type indices.
Moves, copies, cleanup, early exits and the order of the arms remain in
the generated code. The Lean interpreter checks ownership dynamically.
"""
from copy import deepcopy
import json
from pathlib import Path

from get_allocation import KEY, U8, VALUE, name, require
from history_core import COPY, DELETE, DEPTH, LINK, PUT
from linked_goals import prove_module
from receipt_identity import canonical
from table_updates import INSERT, NEW, REMOVE
from undo_core import constructor, instruction_fields, number


def same(actual, expected, reason):
    # In Python False compares equal to 0, including inside a type index.
    require(canonical(actual) == canonical(expected), reason)


def qualified(label):
    # The specialized item name itself can contain further separators.
    module, item = label.split("::", 1)
    return dict(module=module, name=item)


def projection(program, item):
    require(item in (PUT, DELETE), "expected a public edit")
    types, functions = program["types"], program["fns"]
    vec, view = {"Vec": U8}, {"Slice": U8}
    prev, depth, tag_ty = {"Option": vec}, {"Int": "U64"}, {"Int": "U32"}

    def declaration(kind, label):
        expected = qualified(label)
        i, = (i for i, entry in enumerate(types) if kind in entry and entry[kind]["name"] == expected)
        return i, types[i][kind]

    def record(label, fields, *, copy=False, origin=None):
        i, decl = declaration("Struct", label)
        require(decl["copy"] is copy and decl.get("origin") == origin, f"changed {label} record")
        same(decl["fields"], [dict(name=n, ty=t) for n, t in fields], f"changed {label} fields")
        return {"Struct": i}

    def refined(label):
        i, decl = declaration("Refine", "kvstore::" + label)
        return {"Refined": i}, decl["base"]

    error = record("prelude::AllocError", [], copy=True)
    key = record("string::String", [("storage", vec)])
    entry = record("prelude::(string::String,Vec<u8>)", [("0", key), ("1", vec)], origin="Tuple")
    table_name = "collections::HashMap<string::String,Vec<u8>>"
    table = record(table_name, [("buckets", {"Array": [{"Vec": entry}, 4]})], origin="Instance")
    node, raw = refined("UndoNode")
    box = {"Box": node}
    stack = {"Option": box}
    parts = [("key", key), ("prev", prev), ("rest", stack), ("depth", depth)]
    same(raw, record("kvstore::{fields#UndoNode}", parts), "unexpected node representation")
    store, base = refined("Store")
    fields = [("map", table), ("undo", stack)]
    same(base, record("kvstore::{fields#Store}", fields), "unexpected store representation")

    payloads = {}

    def result(label, success):
        i, decl = declaration("Enum", f"prelude::Result<{label},prelude::AllocError>")
        require(decl["origin"] == "Instance" and decl["variants"] == ["Ok", "Err"], "wrong Result tags")
        same(decl["payloads"], [[success], [error]], "wrong Result payload")
        payloads[i] = success
        return {"Enum": i}

    reply = result("()", "Unit") if item == PUT else result("bool", "Bool")
    found = result("Option<Vec<u8>>", prev)
    sizes = result("u64", depth)
    keys = result("string::String", key)
    data = result("Vec<u8>", vec)
    targets = {}

    def function(label, op, params, ret, *, alloc=False, public=True, heap=None):
        qname = qualified(label)
        i, = (i for i, f in enumerate(functions) if f["name"] == qname)
        fn = functions[i]
        require(fn["public"] is public and fn["test"] is False
                and fn["effects"] == (["Alloc"] if alloc else []), f"wrong flags for {label}")
        if heap is None:
            require(fn["intrinsic"] is None and type(fn["body"]) is list and fn["body"],
                    f"unexpected implementation of {label}")
        else:
            require(fn["intrinsic"] == {"Heap": heap} and fn["body"] is None,
                    f"wrong heap specialization for {label}")
        actual = [(x["ty"], x["mutable"], x["ghost"]) for x in fn["locals"][:len(params)]]
        expected = [dict(local=j, mode=mode) for j, (mode, _) in enumerate(params)]
        same((fn["params"], actual, fn["ret"]), (expected, [(t, False, False) for _, t in params], ret),
             f"wrong signature for {label}")
        if op:
            targets[i] = op, params, ret
        return fn

    store_mut, map_mut = ("RefMut", store), ("RefMut", table)
    slice_ref, key_ref = ("Ref", view), ("Ref", key)
    fn = function(item, None, [store_mut] + [slice_ref] * (2 if item == PUT else 1), reply, alloc=True)
    function(DEPTH, "depthOf", [("Ref", stack)], sizes, public=False)
    function(KEY, "makeKey", [slice_ref], keys, alloc=True)
    function(COPY, "copyBytes", [slice_ref], data, alloc=True, public=False)
    function(VALUE, "loadSaved", [("Ref", table), key_ref], found, alloc=True)
    function("@builtin::box_try_new<kvstore::UndoNode>", "makeBox", [("Value", node)], stack,
             alloc=True, heap="BoxTryNew")
    function(NEW, "newMap", [], table)
    function(f"@builtin::mem_replace<{table_name}>", "swapMap", [map_mut, ("Value", table)], table,
             heap="MemReplace")
    function(INSERT, "insertInto", [map_mut, ("Value", key), ("Value", vec)], found, alloc=True)
    function(REMOVE, "removeFrom", [map_mut, key_ref], prev)
    function(LINK, "push", [store_mut, ("Value", box)], "Unit", public=False)
    mutable, ghosts = set(), set()

    def local(i, *, dst=False):
        number(i)
        require(i < len(fn["locals"]) and fn["locals"][i]["ghost"] is False, "non-executable local")
        require(not dst or i >= len(fn["params"]), "cannot bind a parameter")
        return fn["locals"][i]["ty"]

    def operand(op, expected=None):
        mode, arg = constructor(op)
        if mode == "Const":
            if arg == "Unit":
                term, ty = ".unit", "Unit"
            else:
                b, = instruction_fields(arg, "Bool")
                require(type(b) is bool, "invalid Boolean constant")
                term, ty = f"(.flag {str(b).lower()})", "Bool"
        else:
            require(mode in ("Copy", "Move"), "unknown edit operand")
            ty = local(arg)
            term = f"(.{mode.lower()} {arg})"
        if expected is not None:
            same(ty, expected, "wrong operand type")
        return term, ty

    def place(p, *, mut=False):
        i, path = instruction_fields(p, "local", "proj")
        ty = local(i)
        require(type(path) is list, "invalid edit place")
        if mut and i != 0:
            require(fn["locals"][i]["mutable"] is True, "immutable edit target")
            mutable.add(i)
        if path == []:
            return f"(.reg {i})", ty
        if len(path) == 1:
            j, = instruction_fields(path[0], "Field")
            number(j)
            same(ty, store, "unexpected edit field base")
            require(j < len(fields), "unexpected store field")
            return f"(.field {i} {j})", fields[j][1]
        head, field = path
        j, = instruction_fields(field, "Field")
        number(j)
        if head == "Deref":
            same(ty, box, "unexpected edit dereference")
            require(j < len(parts), "unexpected node field")
            return f"(.boxed {i} {j})", parts[j][1]
        variant, = instruction_fields(head, "Variant")
        number(variant)
        same(ty, found, "wrong edited result")
        require(variant == 1 and j == 0 and not mut, "unexpected edit projection")
        return f"(.payload {i} 1 0)", error

    def call(x):
        dst, callee, args, proof = instruction_fields(x, "dst", "callee", "args", "ghost_args")
        fid, = instruction_fields(callee, "Fn")
        number(fid)
        require(fid in targets and proof == [] and type(args) is list, "unexpected edit call")
        op, params, ret = targets[fid]
        terms = [op]
        if ret == "Unit":
            require(dst is None, "unexpected unit destination")
        else:
            same(local(dst, dst=True), ret, "wrong edit call destination")
            terms.append(str(dst))
        for arg, (mode, expected) in zip(args, params, strict=True):
            v, = instruction_fields(arg, {"Ref": "Shared", "RefMut": "Mut", "Value": "Value"}[mode])
            term, ty = operand(v) if mode == "Value" else place(v, mut=mode == "RefMut")
            same(ty, expected, "wrong edit argument type")
            terms.append(term)
        return " ".join(terms)

    def let(x):
        dst, rv = instruction_fields(x, "dst", "rv")
        ty = local(dst, dst=True)
        if rv == "None":
            if ty == prev:
                return f"noValue {dst}"
            same(ty, stack, "wrong None destination")
            return f"noTail {dst}"
        kind, arg = constructor(rv)
        if kind == "Use":
            return f"assign {dst} {operand(arg, ty)[0]}"
        if kind == "Coerce":
            same(ty, node, "wrong node coercion")
            return f"coerce {dst} {operand(arg, raw)[0]}"
        if kind == "Struct":
            index, args = instruction_fields(arg, "ty", "fields")
            number(index)
            same(ty, {"Struct": index}, "wrong struct destination")
            if ty == error:
                require(args == [], "unexpected error fields")
                return f"allocError {dst}"
            same(ty, raw, "wrong node constructor")
            values = [operand(a, t)[0] for a, (_, t) in zip(args, parts, strict=True)]
            return f"makeNode {dst} " + " ".join(values)
        if kind == "Tag":
            p, src = place(arg)
            require(ty == tag_ty and src in (prev, found), "wrong tag types")
            return f"tagOf {dst} {p}"
        if kind == "Load":
            p, src = place(arg)
            same((ty, src), (error, error), "wrong error load")
            return f"fetch {dst} {p}"
        require(kind == "Variant", "unknown edit expression")
        index, tag, args = instruction_fields(arg, "ty", "index", "fields")
        same((ty, {"Enum": index}), (reply, reply), "wrong reply constructor")
        number(tag)
        require(tag <= 1, "wrong reply tag")
        value, = args
        expected = error if tag else payloads[index]
        return f"result {dst} {tag} {operand(value, expected)[0]}"

    def pattern(p, ty):
        if ty == tag_ty:
            if p == "Wildcard":
                return ".wild"
            tag, = instruction_fields(p, "Int")
            require(tag in ("0", "1"), "unknown tag pattern")
            return f".tag {tag}"
        if p == "None":
            same(ty, stack, "wrong absent pattern")
            return ".absent"
        bind, = instruction_fields(p, "Bind")
        tag, slots = instruction_fields(bind, "variant", "binds")
        number(tag)
        dst, = slots
        if ty == stack:
            require(tag == 1, "expected a present box")
            expected = box
        else:
            index, = instruction_fields(ty, "Enum")
            number(index)
            require(index in payloads and tag <= 1, "unexpected Result binding")
            expected = error if tag else payloads[index]
        same(local(dst, dst=True), expected, "wrong binding type")
        return f".bind {tag} {dst}"

    def statement(kind, x, pad):
        if kind == "Let":
            return let(x)
        if kind == "Call":
            return call(x)
        if kind == "Drop":
            p, = instruction_fields(x, "place")
            term, ty = place(p, mut=bool(p["proj"]))
            require(ty in (key, vec, found, table, prev, box), "unexpected drop type")
            return f"release {term}"
        if kind == "Assign":
            p, src = instruction_fields(x, "place", "src")
            term, ty = place(p, mut=True)
            return f"write {term} {operand(src, ty)[0]}"
        if kind == "VariantCheck":
            p, tag = instruction_fields(x, "place", "variant")
            term, ty = place(p)
            number(tag)
            require(ty == found and tag <= 1, "unexpected variant check")
            return f"checkTag {term} {tag}"
        if kind == "Switch":
            op, arms = instruction_fields(x, "scrutinee", "arms")
            term, ty = operand(op)
            require(type(arms) is list and len(arms) == 2, "expected two edit arms")
            branches = []
            for arm in arms:
                pat, body = instruction_fields(arm, "pattern", "body")
                branches.append(f"({pattern(pat, ty)}, {block(body, pad + '    ')})")
            return f"branch {term} [" + (",\n" + pad + "  ").join(branches) + "]"
        require(kind == "Return", "unknown edit instruction")
        value, = instruction_fields(x, "value")
        return f"exit {operand(value, reply)[0]}"

    def ghost(arg):
        kind, data = constructor(arg)
        if kind == "Let":
            dst, value = instruction_fields(data, "dst", "value")
            number(dst)
            require(dst < len(fn["locals"]) and fn["locals"][dst]["ghost"] is True,
                    "ghost binding to an executable local")
            ghosts.add(dst)
            same(fn["locals"][dst]["ty"], value["ty"], "wrong ghost binding type")
        elif kind == "Assert":
            instruction_fields(data, "hint", "prop")
        else:
            require(kind == "LemmaCall", "unsupported ghost statement")
            instruction_fields(data, "lemma", "args")

    def block(stmts, pad):
        require(type(stmts) is list, "invalid edit block")
        terms = []
        for stmt in stmts:
            form, _, _ = instruction_fields(stmt, "kind", "site", "span")
            kind, arg = constructor(form)
            if kind == "Ghost":
                ghost(arg)
            else:
                terms.append(statement(kind, arg, pad))
        return "[" + (",\n" + pad).join(terms) + "]"

    body = block(fn["body"], "   ")
    for i, slot in enumerate(fn["locals"]):
        require(slot["ghost"] is (i in ghosts) and slot["mutable"] is (i in mutable),
                "unexpected edit local flags")
    return "  " + body


def controls(program):
    """Mutate actual Core before projection. Keep the original program intact."""
    functions = program["fns"]
    ids = {name(f): i for i, f in enumerate(functions)}

    def live(body):
        return [row for row in body if "Ghost" not in row["kind"]]

    def change(item, edit):
        fs = functions.copy()
        fn = fs[ids[item]] = deepcopy(fs[ids[item]])
        rows = live(fn["body"])
        code = [row["kind"] for row in rows]

        def arm(i, n):
            return code[i]["Switch"]["arms"][n]["body"]

        if edit == "putWrongKey":
            code[8]["Call"]["args"][0]["Shared"]["local"] = 2
        elif edit == "putMaskInsert":
            variant = live(arm(35, 1))[2]["kind"]["Let"]["rv"]["Variant"]
            variant.update(index=0, fields=[{"Const": "Unit"}])
        elif edit == "putLeakBox":
            failure = arm(35, 1)
            failure.remove(live(failure)[4])
        elif edit == "putCopyOwner":
            code[30]["Call"]["args"][1]["Value"] = {"Copy": 14}
        elif edit == "deleteMiss":
            live(arm(27, 1))[0]["kind"]["Let"]["rv"]["Use"]["Const"]["Bool"] = True
        elif edit == "deleteLeakKey":
            fn["body"].remove(rows[33])
        elif edit == "wrongSwap":
            code[28]["Call"]["callee"]["Fn"] = ids["@builtin::mem_replace<Option<Box<kvstore::UndoNode>>>"]
        elif edit == "wrongBox":
            box = code[24]["Call"]["callee"]["Fn"]
            fs[box] = deepcopy(fs[box])
            fs[box]["intrinsic"] = {"Heap": "MemReplace"}
        elif edit == "wrongMode":
            fn["params"][0]["mode"] = "Ref"
        elif edit == "wrongDestination":
            code[16]["Call"]["dst"] = 21
        elif edit == "wrongOperand":
            code[14]["Let"]["rv"]["Struct"]["fields"][1] = {"Move": 21}
        elif edit == "wrongBinding":
            arm_data = code[17]["Switch"]["arms"][0]
            arm_data["pattern"]["Bind"]["binds"] = [20]
        elif edit == "wrongMutability":
            fn["locals"][32]["mutable"] = False
        elif edit == "wrongAnnotation":
            fn["locals"][38]["ghost"] = False
        elif edit == "extraStatement":
            arm(35, 0).append(dict(rows[0], kind={"Continue": {}}))
        elif edit == "booleanIndex":
            code[4]["Call"]["args"][0]["Shared"]["local"] = True
        else:
            raise ValueError(edit)
        return projection(dict(program, fns=fs), item)

    malformed = [
        (PUT, "wrongSwap", "unexpected edit call"),
        (PUT, "wrongBox", "wrong heap specialization for @builtin::box_try_new<kvstore::UndoNode>"),
        (PUT, "wrongMode", f"wrong signature for {PUT}"),
        (PUT, "wrongDestination", "wrong edit call destination"),
        (DELETE, "wrongOperand", "wrong operand type"),
        (DELETE, "wrongBinding", "wrong binding type"),
        (DELETE, "wrongMutability", "immutable edit target"),
        (DELETE, "wrongAnnotation", "ghost binding to an executable local"),
        (PUT, "extraStatement", "unknown edit instruction"),
        (DELETE, "booleanIndex", "expected a Core index"),
    ]
    for item, label, message in malformed:
        try:
            change(item, label)
        except ValueError as exc:
            if str(exc) != message:
                raise
        else:
            raise ValueError(f"accepted malformed edit {label}")

    edits = [(PUT, "putWrongKey"), (PUT, "putMaskInsert"), (PUT, "putLeakBox"), (PUT, "putCopyOwner"),
             (DELETE, "deleteMiss"), (DELETE, "deleteLeakKey")]
    return "\n\n".join(f"private def {label} : List Step :=\n{change(item, label)}" for item, label in edits)


def render(program):
    source = Path(__file__).with_name("EditCore.lean.inc").read_text(encoding="utf-8")
    for marker in ("@put@", "@delete@", "@edits@"):
        require(source.count(marker) == 1, f"missing or repeated edit site {marker}")
    return (source.replace("@put@", projection(program, PUT))
            .replace("@delete@", projection(program, DELETE))
            .replace("@edits@", controls(program)))


def check(work, env):
    program = json.loads((work / "core.json").read_bytes())
    prove_module(work, "EditCore", "", render(program), env)
    print("Replayed put and delete Core and six changed instruction outcomes. "
          "Rejected ten malformed projections.", flush=True)
