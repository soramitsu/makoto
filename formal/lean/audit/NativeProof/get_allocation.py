"""Project the three compiled read bodies to their branch and reservation traces.

The projection follows normal returns. Other proofs check the bytes, table
invariant, bounds and valid inputs. Treat the pure find result as arbitrary.
"""
from copy import deepcopy
import json
from pathlib import Path

from linked_goals import prove_module

GET = "kvstore::get"
KEY = "string::string::String::try_from"
VALUE = "collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone"


def name(f):
    return f["name"]["module"] + "::" + f["name"]["name"]


def original(program):
    bodies = {name(f): f for f in program["fns"] if name(f) in (GET, KEY, VALUE)}
    for item in (KEY, VALUE, GET):
        typ = program["types"][bodies[item]["ret"]["Enum"]]["Enum"]
        if typ["variants"] != ["Ok", "Err"] or typ["origin"] != "Instance":
            raise ValueError(f"unexpected result tags in {item}")
    return bodies


def project(program):
    bodies = original(program)
    # Each value tracked below is a Boolean Lean expression denoting a tag
    # (Ok or Some) or the answer to a reservation request. Missing facts
    # cannot be used by a branch or a return.
    def emit(item, block, facts, trace):
        def read(op):
            if not isinstance(op, dict) or len(op) != 1:
                raise ValueError("expected a local operand")
            kind, index = next(iter(op.items()))
            if kind not in ("Move", "Copy") or index not in facts:
                raise ValueError(f"unknown branch or return operand {op}")
            return facts[index]

        def branch(test, yes, no, tail):
            lhs = emit(item, yes + tail, facts.copy(), trace)
            rhs = emit(item, no + tail, facts.copy(), trace)
            return f"(if {test} then {lhs} else {rhs})"

        for pc, stmt in enumerate(block):
            kind, s = next(iter(stmt["kind"].items()))
            if kind in ("Ghost", "BoundsCheck"):
                continue
            if kind == "Drop":
                facts.pop(s["place"]["local"], None)
            elif kind == "Let":
                dst, rv = s["dst"], s["rv"]
                if "Use" in rv:
                    origin = next(iter(rv["Use"].values()))
                    if origin in facts:
                        facts[dst] = read(rv["Use"])
                    else:
                        facts.pop(dst, None)
                elif "Variant" in rv:
                    v = rv["Variant"]
                    if {"Enum": v["ty"]} != bodies[item]["ret"] or v["index"] not in (0, 1):
                        raise ValueError("unexpected result constructor")
                    facts[dst] = "true" if v["index"] == 0 else "false"
                elif "Unary" in rv and rv["Unary"]["op"] == "Not":
                    facts[dst] = f"(!{read(rv['Unary']['arg'])})"
                elif rv == "None" or set(rv) in ({"Some"}, {"Struct"}, {"Len"}):
                    facts.pop(dst, None)
                else:
                    raise ValueError(f"unsupported read expression {rv}")
            elif kind == "Call":
                called = program["fns"][s["callee"]["Fn"]]
                dst, intrinsic = s["dst"], called["intrinsic"]
                for arg in s["args"]:
                    if "Mut" in arg:
                        facts.pop(arg["Mut"]["local"], None)
                facts.pop(dst, None)
                if intrinsic == {"Heap": "VecTryReserve"} and item in (KEY, VALUE):
                    stage = "key" if item == KEY else "value"
                    facts[dst] = stage
                    trace += f" ++ [.{stage} {stage}]"
                elif intrinsic in ({"Heap": "VecNew"}, {"Heap": "VecExtendFromSlice"}):
                    continue
                elif name(called) in (KEY, VALUE) and item == GET:
                    call = "copyKey key" if name(called) == KEY else "copyValue hit value"
                    facts[dst] = f"({call}).1"
                    trace += f" ++ ({call}).2"
                elif name(called) == "collections::find" and not called["effects"] and item == VALUE:
                    facts[dst] = "hit"
                    trace += " ++ [.find hit]"
                elif name(called) != "collections::bucket" or called["effects"] or item != VALUE:
                    raise ValueError(f"unmodelled read call {name(called)}")
            elif kind == "If":
                return branch(read(s["cond"]), s["then_block"], s["else_block"], block[pc + 1:])
            elif kind == "Switch":
                yes, no = s["arms"]
                a, b = yes["pattern"], no["pattern"]
                if item == GET:
                    if a["Bind"]["variant"] != 0 or b["Bind"]["variant"] != 1:
                        raise ValueError("wrong key conversion arms")
                elif item != VALUE or "Some" not in a or b != "None":
                    raise ValueError("wrong search arms")
                return branch(read(s["scrutinee"]), yes["body"], no["body"], block[pc + 1:])
            elif kind == "Return":
                return f"({read(s['value'])}, {trace})"
            else:
                raise ValueError(f"unsupported read statement {kind}")
        raise ValueError("missing read return")

    return [emit(item, bodies[item]["body"], {}, "[]") for item in (KEY, VALUE, GET)]


def check(work, env):
    program = json.loads((work / "core.json").read_bytes())
    key, value, get = project(program)
    # Invert the key and value reservation guards independently. These
    # changed programs take the error arm on a successful reservation.
    mutants = []
    for item, position in ((KEY, 0), (VALUE, 1)):
        changed = deepcopy(program)
        block = original(changed)[item]["body"]
        if item == VALUE:
            switch, = [s["kind"]["Switch"] for s in block if "Switch" in s["kind"]]
            block = switch["arms"][0]["body"]
        guard, = [s["kind"]["Let"] for s in block if "Unary" in s["kind"].get("Let", {}).get("rv", {})]
        guard["rv"] = {"Use": guard["rv"]["Unary"]["arg"]}
        mutants.append(project(changed)[position])
    template = Path(__file__).with_name("GetAllocation.lean.inc").read_text(encoding="utf-8")
    for slot, term in zip(("copyKey", "copyValue", "read", "badKey", "badValue"), [key, value, get, *mutants]):
        template = template.replace(f"@{slot}@", term)
    prove_module(work, "GetAllocation", "", template, env)
    print("Checked get, both reservation traces, both search outcomes and two inverted guards.", flush=True)
