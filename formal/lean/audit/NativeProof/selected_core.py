"""Project the selected bucket operations and the helper that swaps one value.

Check the nominal types and borrowed places before emitting instructions.
The caller's bounds witness is a separate local from the supplied index.
"""
from copy import deepcopy
import json
from pathlib import Path

from get_allocation import FIND, INDEX, U8, name, require
from linked_goals import prove_module
from receipt_identity import canonical
from table_updates import ERASE, REPLACE, SET, check_bodies, executable
from undo_core import constructor, instruction_fields, number


def project(program):
    check_bodies(program)
    functions, types = program["fns"], program["types"]

    def resolve(item):
        i, = (i for i, f in enumerate(functions) if name(f) == item)
        return i

    find = functions[resolve(FIND)]
    chain, key = (slot["ty"] for slot in find["locals"][:2])
    entry, vector = chain["Vec"], {"Vec": U8}
    fields = [dict(name="0", ty=key), dict(name="1", ty=vector)]
    for ty in (entry, key):
        number(ty["Struct"])
        require(ty["Struct"] < len(types), "unknown selected type")
    record = types[key["Struct"]]["Struct"]
    require(name(record) == "string::String" and record["copy"] is False
            and record["fields"] == [dict(name="storage", ty=vector)], "wrong key representation")
    pair = types[entry["Struct"]]["Struct"]
    require(name(pair) == "prelude::(string::String,Vec<u8>)" and pair["origin"] == "Tuple"
            and pair["copy"] is False and canonical(pair["fields"]) == canonical(fields),
            "wrong bucket entry type")

    def target(item, params, locals_, ret, *, op=None):
        index = resolve(item)
        fn = functions[index]
        rows = [(s["ty"], s["ghost"], s["mutable"]) for s in fn["locals"]]
        expected = [(ty, mode == "Ghost", False) for mode, ty in params]
        expected.extend((ty, False, False) for ty in locals_)
        signature = [dict(local=i, mode=mode) for i, (mode, _) in enumerate(params)]
        require(canonical((rows, fn["params"], fn["ret"])) == canonical((expected, signature, ret))
                and fn["effects"] == [] and fn["test"] is False and fn["public"] is (op is not None),
                f"unexpected selected signature in {item}")
        if op:
            require(fn["intrinsic"] == {"Heap": op} and fn["body"] is None, f"expected {op}")
        else:
            require(fn["intrinsic"] is None and fn["body"], f"missing selected body in {item}")
        return index

    borrowed, size, data = ("RefMut", chain), ("Value", INDEX), ("Value", vector)

    def ghosts(ty):
        return [("Ghost", {"Seq": ty}), ("Ghost", "MathInt")]

    swap = target("@builtin::mem_replace<Vec<u8>>", [("RefMut", vector), data], [], vector, op="MemReplace")
    remove = target("@builtin::vec_remove<(string::String,Vec<u8>)>", [borrowed, size], [], entry, op="VecRemove")
    change = target(SET, [("RefMut", entry), data, *ghosts(entry)], [vector, vector], vector)
    update = target(REPLACE, [borrowed, size, data, *ghosts(chain)], [INDEX, vector, vector], vector)
    erase = target(ERASE, [borrowed, size, *ghosts(chain)], [entry, entry], entry)

    def emit(index, body):
        fn = functions[index]
        slots = fn["locals"]

        def local(i, expected, *, dst=False):
            n = number(i)
            require(0 < i < len(slots) and not slots[i]["ghost"] and (not dst or i >= len(fn["params"]))
                    and canonical(slots[i]["ty"]) == canonical(expected), "wrong selected local")
            return n

        def operand(op, ty):
            mode, src = constructor(op)
            if mode == "Const":
                require(ty == INDEX and src == {"Int": {"ty": "Usize", "value": "0"}}, "wrong index literal")
                return ".zero"
            require(mode in ("Move", "Copy"), "invalid selected operand")
            return f"(.{mode.lower()} {local(src, ty)})"

        def step(row):
            kind, x = constructor(row)
            if kind == "BoundsCheck":
                dst, src, place = instruction_fields(x, "dst", "index", "place")
                require(index == update and canonical(place) == canonical(dict(local=0, proj=[])),
                        "unexpected bucket check")
                return f"bounds {local(dst, INDEX, dst=True)} {operand(src, INDEX)}"
            if kind == "Call":
                dst, callee, args, arity = instruction_fields(x, "dst", "callee", "args", "ghost_args")
                callee, = instruction_fields(callee, "Fn")
                number(callee)
                require(callee == {change: swap, update: change, erase: remove}[index]
                        and arity == (2 if callee == change else 0), "wrong selected call")
                ref, arg = args
                place, = instruction_fields(ref, "Mut")
                base, path = instruction_fields(place, "local", "proj")
                require(number(base) == "0", "wrong exclusive reference")
                op, = instruction_fields(arg, "Value")
                out = local(dst, fn["ret"], dst=True)
                if callee == swap:
                    require(canonical(path) == canonical([{"Field": 1}]), "wrong value projection")
                    return f"swap {out} {operand(op, vector)}"
                if callee == remove:
                    require(path == [], "expected a mutable bucket")
                    return f"removeAt {out} {operand(op, INDEX)}"
                at, = path
                checked, = instruction_fields(at, "Index")
                return f"setAt setBody {out} {local(checked, INDEX)} {operand(op, vector)}"
            ret = fn["ret"]
            if kind == "Let":
                dst, expr = instruction_fields(x, "dst", "rv")
                op, = instruction_fields(expr, "Use")
                return f"assign {local(dst, ret, dst=True)} {operand(op, ret)}"
            require(kind == "Return", "unexpected selected statement")
            value, = instruction_fields(x, "value")
            return "exit " + operand(value, ret)

        return "  [" + ",\n   ".join(map(step, body)) + "]"

    def block(i):
        rows = functions[i]["body"]
        for stmt in rows:
            if "Ghost" in stmt["kind"]:
                proof, = instruction_fields(stmt["kind"]["Ghost"], "LemmaCall")
                instruction_fields(proof, "lemma", "args")
            elif "Call" in stmt["kind"]:
                require(type(stmt["kind"]["Call"]["ghost_args"]) is list, "invalid selected ghost arguments")
        return executable(rows)

    return {key: (i, block(i)) for key, i in (("set", change), ("replace", update), ("erase", erase))}, emit


def render(program):
    methods, emit = project(program)
    proof = Path(__file__).with_name("SelectedCore.lean.inc").read_text(encoding="utf-8")
    fragments = {label: emit(i, rows) for label, (i, rows) in methods.items()}

    def change(label, edit):
        i, clean = methods[label]
        rows = deepcopy(clean)
        edit(rows)
        code = emit(i, rows)
        require(code != fragments[label], "ineffective selected control")
        return code

    fragments.update({
        "copyInput": change("set", lambda s: s[0]["Call"]["args"][1].update(Value={"Copy": 1})),
        "useMoved": change("set", lambda s: s[2]["Return"].update(value={"Move": 1})),
        "noBounds": change("replace", lambda s: s.pop(0)),
        "first": change("replace", lambda s: s[0]["BoundsCheck"].update(
            index={"Const": {"Int": {"ty": "Usize", "value": "0"}}})),
        "copyPair": change("erase", lambda s: s[2]["Return"].update(value={"Copy": 5})),
        "eraseFirst": change("erase", lambda s: s[0]["Call"]["args"][1].update(
            Value={"Const": {"Int": {"ty": "Usize", "value": "0"}}})),
    })
    for key, code in fragments.items():
        marker = f"@{key}@"
        require(proof.count(marker) == 1, f"expected one selected marker {marker}")
        proof = proof.replace(marker, code)
    return proof


def check(work, env):
    program = json.loads((work / "core.json").read_bytes())
    prove_module(work, "SelectedCore", "", render(program), env)
    print("Replayed set_value, replace_selected and erase_selected, with six changed instruction paths.",
          flush=True)
