"""Checks on the projection of admitted Core to Windows.Source."""

import json
import unittest
from unittest.mock import patch

from core_translate import translate


BYTE, SIZE = {"Int": "U8"}, {"Int": "Usize"}
BUFFER, MAYBE = {"Slice": BYTE}, {"Option": BYTE}


def raw(program):
    return json.dumps(program, sort_keys=True, separators=(",", ":")).encode()


def literal(n, ty="U8"):
    return {"Const": {"Int": {"ty": ty, "value": str(n)}}}


def function(name, types, body, modes=()):
    return dict(name=dict(module="main", name=name), test=False, intrinsic=None, effects=["Io"], ret=BYTE,
                locals=[dict(ty=t, ghost=False, mutable=False, origin={"Temp": i}) for i, t in enumerate(types)],
                params=[dict(local=i, mode=m) for i, m in enumerate(modes)],
                body=[dict(kind=stmt) for stmt in body])


def call(dst, fn, *args):
    return dict(dst=dst, callee={"Fn": fn}, args=list(args), ghost_args=[])


class TranslationTests(unittest.TestCase):
    def reject(self, program, edits):
        for obj, key, changed in edits:
            with self.subTest(field=key, changed=changed), patch.dict(obj, {key: changed}), self.assertRaises(ValueError):
                translate(raw(program))

    def test_read_switch_and_branch(self):
        read = dict(name=dict(module="@builtin", name="read_byte"), test=False, intrinsic="ReadByte",
                    locals=[], params=[], body=None, effects=["Io"], ret=MAYBE)
        invoke = call(0, 0)
        eq = dict(lhs={"Copy": 1}, op="Eq", rhs=literal(255))
        add = dict(lhs={"Copy": 1}, op="Add", rhs=literal(1))
        branch = dict(cond={"Copy": 2}, then_block=[dict(kind={"Return": {"value": literal(0)}})],
                      else_block=[dict(kind={"Let": {"dst": 3, "rv": {"Binary": add}}}),
                                  dict(kind={"Return": {"value": {"Copy": 3}}})])
        switch = dict(scrutinee={"Copy": 0}, arms=[
            dict(pattern={"Some": 1}, body=[dict(kind={"Let": {"dst": 2, "rv": {"Binary": eq}}}),
                                           dict(kind={"If": branch})]),
            dict(pattern="None", body=[dict(kind={"Return": {"value": literal(77)}})])])
        main = function("main", [MAYBE, BYTE, "Bool", BYTE], [{"Call": invoke}, {"Switch": switch}])
        program = dict(fns=[read, main], entry=1)
        term = ("⟨[none, some ⟨4, [.read 0, .switch (.copy 0) 1 "
                "[.bind 2 (.binary .eq (.copy 1) (.lit 255)), .branch (.copy 2) [.ret (.lit 0)] "
                "[.bind 3 (.binary .add8 (.copy 1) (.lit 1)), .ret (.copy 3)]] [.ret (.lit 77)]]⟩], 1⟩")
        self.assertEqual(translate(raw(program)), term)
        self.assertEqual(translate(raw(program) + b"\n"), term)
        with patch.dict(add, op="AddWrap"):
            self.assertEqual(translate(raw(program)), term.replace(".add8", ".addWrap8"))
        for op, name in (("BitAnd", "and8"), ("BitOr", "or8"), ("BitXor", "xor8")):
            with self.subTest(op=op), patch.dict(add, op=op):
                self.assertEqual(translate(raw(program)), term.replace(".add8", "." + name))
                self.reject(program, [(add, "rhs", literal(1, "Usize")), (main["locals"][3], "ty", SIZE)])
        with patch.dict(branch, then_block=branch["else_block"], else_block=branch["then_block"]):
            self.assertNotEqual(translate(raw(program)), term)
        self.reject(program, [
            (program, "entry", 0), (program, "entry", -1), (read, "name", main["name"]),
            (read, "intrinsic", "Println"), (read, "body", []), (read, "ret", BYTE), (read, "test", True),
            (main, "test", True), (main, "test", 0), (main, "unknown", False), (main, "effects", []),
            (main["locals"][0], "unknown", False), (main["body"][0], "unknown", False),
            (branch["then_block"][0], "unknown", False),
            (invoke, "unknown", 0), (add, "unexpected", 1),
            (invoke, "args", [{"Value": literal(0)}]), (invoke, "callee", {"Fn": 1}),
            (invoke, "ghost_args", [0]), (invoke, "dst", False), (invoke, "dst", 7),
            (switch, "arms", switch["arms"][::-1]), (switch["arms"][0], "pattern", {"Some": 2}),
            (switch, "scrutinee", {"Copy": 1}), (branch, "cond", {"Copy": 1}),
            (eq, "rhs", literal(256)), (eq, "rhs", literal(255, "Usize")),
            (add, "op", "Sub"), (add, "op", "Xor"), (add, "lhs", {"Copy": 2}),
            (add, "rhs", literal("01")), (add, "rhs", literal("-1")), (add, "rhs", literal("1) --")),
            (main["locals"][3], "ghost", True), (main["locals"][3], "ty", {"Int": "U16"}),
            (main["body"][1], "kind", {"Unreachable": None}),
        ])

    def test_checked_index_and_mutable_arguments(self):
        ptr = dict(local=0, proj=[])
        elem = dict(local=0, proj=[{"Index": 2}])
        check = dict(dst=2, place=ptr, index={"Copy": 1})
        cast = dict(arg={"Copy": 1}, to="U8", wrapping=False)
        store = dict(place=elem, src={"Copy": 3})
        sub = dict(lhs={"Copy": 1}, op="Sub", rhs=literal(1, "Usize"))
        diff = dict(lhs={"Copy": 4}, op="SubWrap", rhs={"Copy": 3})
        invoke = call(0, 1, {"Scratch": 8}, {"Value": literal(7, "Usize")})
        inner = call(4, 2, {"Mut": ptr}, {"Value": {"Copy": 5}})
        main = function("main", [BYTE], [{"Call": invoke}, {"Return": {"value": {"Copy": 0}}}])
        f = function("visit", [BUFFER, SIZE, SIZE, BYTE, BYTE, SIZE, BYTE], [
            {"BoundsCheck": check}, {"Let": {"dst": 3, "rv": {"Cast": cast}}}, {"Assign": store},
            {"Let": {"dst": 5, "rv": {"Binary": sub}}}, {"Call": inner},
            {"Let": {"dst": 6, "rv": {"Binary": diff}}}, {"Return": {"value": {"Copy": 6}}},
        ], ["RefMut", "Value"])
        load = function("load", [BUFFER, SIZE, SIZE, BYTE], [
            {"BoundsCheck": check}, {"Let": {"dst": 3, "rv": {"Load": elem}}},
            {"Return": {"value": {"Copy": 3}}},
        ], ["RefMut", "Value"])
        program = dict(entry=0, fns=[main, f, load])
        term = translate(raw(program))
        self.assertEqual(term, "⟨[some ⟨1, [.call 0 1 [.scratch 8, .value (.lit 7)], .ret (.copy 0)]⟩, "
                         "some ⟨7, [.check 2 0 (.copy 1), .bind 3 (.cast8 (.copy 1)), .store 0 2 (.copy 3), "
                         ".bind 5 (.binary .sub (.copy 1) (.lit 1)), .call 4 2 [.mut 0, .value (.copy 5)], "
                         ".bind 6 (.binary .subWrap8 (.copy 4) (.copy 3)), .ret (.copy 6)]⟩, "
                         "some ⟨4, [.check 2 0 (.copy 1), .bind 3 (.load 0 2), .ret (.copy 3)]⟩], 0⟩")
        with patch.dict(diff, lhs=diff["rhs"], rhs=diff["lhs"]):
            self.assertIn(".subWrap8 (.copy 3) (.copy 4)", translate(raw(program)))
        self.reject(program, [
            (f["params"][0], "mode", "Ref"), (f["params"][1], "local", 0),
            (f["locals"][1], "mutable", True), (f["locals"][2], "mutable", True),
            (f["locals"][2], "origin", {"Source": {"name": "index", "shadow": 0}}),
            (f["body"][3]["kind"]["Let"], "dst", 1), (f["body"][3]["kind"]["Let"], "dst", 2),
            (f["body"][5]["kind"]["Let"], "dst", 4),
            (f, "effects", []), (elem, "proj", [{"Index": 1}]),
            (invoke, "args", invoke["args"][::-1]), (invoke, "args", invoke["args"][:1]),
            (invoke["args"][0], "Scratch", 0), (invoke["args"][0], "Scratch", True),
            (invoke["args"][0], "Scratch", 64 * 1024 * 1024 + 1),
            (invoke["args"][1], "Value", literal(2**64, "Usize")), (inner["args"][0], "Mut", elem),
            (elem, "proj", []), (elem, "proj", [{"Index": 3}]), (elem, "local", 1),
            (check, "index", literal(0)), (check, "dst", 3), (store, "src", {"Copy": 1}),
            (cast, "wrapping", True), (cast, "to", "I8"), (sub, "op", "Add"), (diff, "op", "Sub"),
        ])

    def test_distinct_loans_and_bounds_provenance(self):
        left, right = dict(local=0, proj=[]), dict(local=1, proj=[])
        allocate = call(0, 1, {"Scratch": 4}, {"Scratch": 4})
        main = function("main", [BYTE], [{"Call": allocate}, {"Return": {"value": {"Copy": 0}}}])
        inner = call(2, 2, {"Mut": left}, {"Mut": right})
        relay = function("relay", [BUFFER, BUFFER, BYTE], [
            {"Call": inner}, {"Return": {"value": {"Copy": 2}}},
        ], ["RefMut", "RefMut"])
        check = dict(dst=2, place=left, index=literal(0, "Usize"))
        elem = dict(local=0, proj=[{"Index": 2}])
        load = function("load", [BUFFER, BUFFER, SIZE, BYTE, "Bool"], [
            {"BoundsCheck": check}, {"Let": {"dst": 3, "rv": {"Load": elem}}},
            {"Return": {"value": {"Copy": 3}}},
        ], ["RefMut", "RefMut"])
        relay["effects"] = load["effects"] = []
        program = dict(entry=0, fns=[main, relay, load])
        term = translate(raw(program))
        self.assertIn(".call 0 1 [.scratch 4, .scratch 4]", term)
        self.assertIn(".call 2 2 [.mut 0, .mut 1]", term)
        body = load["body"]
        cond = dict(kind={"Let": dict(dst=4, rv={"Binary": dict(lhs=literal(0), op="Eq", rhs=literal(1))})})
        branch = dict(kind={"If": dict(cond={"Copy": 4}, then_block=body[:1], else_block=[])})
        self.reject(program, [
            (inner, "args", [{"Mut": left}, {"Mut": left}]), (main, "effects", []),
            (check, "place", right), (elem, "local", 1),
            (load, "body", [cond, branch, *body[1:]]), (load, "body", [body[1], body[0], body[2]]),
        ])

    def test_reject_ambiguous_encodings(self):
        main = function("main", [BYTE], [{"Return": {"value": literal(0)}}])
        data = raw(dict(entry=0, fns=[main]))
        for changed in (data.replace(b'"entry":0', b'"entry":1,"entry":0'), data + b"\n\n", data[:-1]):
            with self.assertRaises(ValueError):
                translate(changed)


if __name__ == "__main__":
    unittest.main()
