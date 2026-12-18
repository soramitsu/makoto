"""Mutation controls for the admitted Core projection into Windows.Writer."""

import json
import unittest
from unittest.mock import patch

from writer_translate import translate


U8, U16, U32, SIZE = ({"Int": tag} for tag in ("U8", "U16", "U32", "Usize"))


def raw(program):
    return json.dumps(program, sort_keys=True, separators=(",", ":")).encode()


def number(n, ty):
    return {"Const": {"Int": {"ty": ty, "value": str(n)}}}


def block(*kinds):
    return [dict(kind=kind) for kind in kinds]


def function(name, types, body, modes=(), ret="Unit", mutable=()):
    return dict(name=dict(module="main", name=name), test=False, intrinsic=None, effects=["Io"], ret=ret,
                locals=[dict(ty=t, ghost=False, mutable=i in mutable) for i, t in enumerate(types)], body=body,
                params=[dict(local=i, mode=m) for i, m in enumerate(modes)])


def builtin(name, op, *types):
    fn = function(name, types, None, ["Value"] * len(types))
    fn["intrinsic"] = op
    fn["name"]["module"] = "@builtin"
    return fn


def call(index, *args, dst=None):
    return {"Call": dict(dst=dst, callee={"Fn": index}, args=list(args), ghost_args=[])}


def bind(dst, value):
    return {"Let": dict(dst=dst, rv=value)}


class WriterTranslationTests(unittest.TestCase):
    def reject(self, program, edits):
        for obj, key, changed in edits:
            with self.subTest(field=key, changed=changed), patch.dict(obj, {key: changed}), self.assertRaises(ValueError):
                translate(raw(program))

    def test_stdout_and_function_numbering(self):
        text = {"Bytes": [65, 0, 255]}
        signed = number(-7, "I64")
        print_args = [{"Const": {"Bool": True}}, signed, number(2**64 - 1, "U64"), {"Const": text}]
        calls = [call(i, {"Value": arg}) for i, arg in enumerate(print_args)]
        main = function("main", [], block(*calls, call(4), {"Return": {"value": None}}))
        ignored = function("test", [], block("Unreachable"))
        ignored["test"] = True
        fns = [builtin("print_bool", "PrintBool", "Bool"), builtin("print_int", "PrintInt", {"Int": "I64"}),
               builtin("print_uint", "PrintUint", {"Int": "U64"}), builtin("print_str", "PrintStr"),
               builtin("println", "Println"), ignored, main]
        program = dict(entry=6, fns=fns)
        term = ("⟨[none, none, none, none, none, none, some ⟨0, [.print .boolean (.flag true), "
                ".print .signed (.num (-7)), .print .unsigned (.num 18446744073709551615), "
                ".bytes [65, 0, 255], .bytes [10], .ret .unit]⟩], 6⟩")
        self.assertEqual(translate(raw(program)), term)
        self.assertEqual(translate(raw(program) + b"\n"), term)
        self.reject(program, [
            (program, "entry", 5), (program, "entry", -1), (ignored, "test", False),
            (main["body"][4]["kind"]["Call"], "callee", {"Fn": 5}),
            (calls[0]["Call"], "callee", {"Fn": 1}), (calls[1]["Call"], "ghost_args", [0]),
            (fns[3], "intrinsic", "ReadByte"), (fns[4], "body", []),
            (text, "Bytes", [-1]), (text, "Bytes", [256]), (text, "Bytes", [True]),
            (signed["Const"]["Int"], "value", "-9223372036854775809"),
            (signed["Const"]["Int"], "value", "-07"), (signed["Const"]["Int"], "value", "7) --"),
        ])

    def test_arrays_loops_and_loans(self):
        buf = dict(local=0, proj=[])
        item = dict(local=0, proj=[{"Index": 2}])
        index = number(0, "Usize")
        check = dict(dst=2, place=buf, index=index)
        loop = dict(head=block(bind(1, {"Use": {"Const": {"Bool": False}}})), cond={"Copy": 1},
                    body=block({"BoundsCheck": check}, {"Assign": dict(place=item, src=number(8, "U32"))}),
                    invariants=[], decreases=[])
        mutable = function("fill", [{"Slice": U32}, "Bool", SIZE],
                           block({"While": loop}, {"Return": {"value": None}}), ["RefMut"])
        shared = function("size", [{"Slice": U32}, SIZE],
                          block(bind(1, {"Len": buf}), {"Return": {"value": {"Copy": 1}}}), ["Ref"], SIZE)
        repeat = dict(elem=number(0, "U32"), len=2)
        mutation = call(1, {"Mut": buf})
        inspect = call(2, {"Shared": buf}, dst=1)
        main = function("main", [{"Array": [U32, 2]}, SIZE],
                        block(bind(0, {"Repeat": repeat}), mutation, inspect, {"Return": {"value": None}}),
                        mutable=[0])
        program = dict(entry=0, fns=[main, mutable, shared])
        self.assertEqual(translate(raw(program)),
                         "⟨[some ⟨2, [.bind 0 (.repeatVal 2 (.num 0)), .call none 1 [.mut 0], "
                         ".call (some 1) 2 [.shared 0], .ret .unit]⟩, "
                         "some ⟨3, [.loop [.bind 1 (.use (.flag false))] (.copy 1) "
                         "[.check 2 0 (.num 0), .assign 0 (some 2) (.num 8)], .ret .unit]⟩, "
                         "some ⟨2, [.bind 1 (.len 0), .ret (.copy 1)]⟩], 0⟩")
        self.reject(program, [
            (repeat, "len", 1), (repeat, "elem", number(0, "U16")), (mutable["params"][0], "local", 1),
            (mutation["Call"], "args", [{"Shared": buf}]), (mutation["Call"], "args", [{"Mut": item}]),
            (inspect["Call"], "dst", None), (inspect["Call"], "args", []),
            (shared["locals"][0], "ty", {"Slice": U16}), (loop, "cond", index),
            (loop, "unroll", True), (loop, "body", block({"Other": None})), (item, "proj", [{"Index": 1}]),
            (item, "proj", [{"Index": 2}, {"Index": 2}]), (check, "index", number(0, "U32")),
            (main["locals"][0], "mutable", False), (shared["locals"][0], "mutable", True),
            (main, "effects", []), (mutable, "effects", ["Io", "Fs"]),
        ])

    def test_exclusive_root_is_unavailable_to_later_or_earlier_copies(self):
        first = {"Mut": {"local": 0, "proj": []}}
        second = {"Value": {"Copy": 0}}
        for modes, arguments in [(["RefMut", "Value"], [first, second]),
                                 (["Value", "RefMut"], [second, first]),
                                 (["RefMut", "RefMut"], [first, first])]:
            with self.subTest(modes=modes):
                callee = function("callee", [U8, U8], block({"Return": {"value": None}}), modes)
                main = function("main", [U8], block(bind(0, {"Use": number(0, "U8")}),
                                                    call(1, *arguments), {"Return": {"value": None}}), mutable=[0])
                with self.assertRaisesRegex(ValueError, "exclusive|overlap"):
                    translate(raw(dict(entry=0, fns=[main, callee])))

    def test_shared_reference_cannot_be_written_or_reborrowed_exclusively(self):
        buf = dict(local=0, proj=[])
        item = dict(local=0, proj=[{"Index": 1}])
        shared = function("inspect", [{"Slice": U8}, SIZE],
                          block({"BoundsCheck": dict(dst=1, place=buf, index=number(0, "Usize"))},
                                {"Assign": dict(place=item, src=number(9, "U8"))}, {"Return": {"value": None}}),
                          ["Ref"])
        mutate = function("mutate", [{"Slice": U8}], block({"Return": {"value": None}}), ["RefMut"])
        main = function("main", [], block({"Return": {"value": None}}))
        for stmt in (shared["body"][1]["kind"], call(2, {"Mut": buf})):
            with patch.dict(shared["body"][1], kind=stmt), self.assertRaisesRegex(ValueError, "immutable"):
                translate(raw(dict(entry=0, fns=[main, shared, mutate])))
        with patch.dict(shared["body"][0]["kind"]["BoundsCheck"], dst=0), \
                self.assertRaisesRegex(ValueError, "binding"):
            translate(raw(dict(entry=0, fns=[main, shared, mutate])))

    def test_shifts_options_and_erased_ghosts(self):
        shift = dict(op="Shr", lhs=number(256, "U16"), rhs=number(8, "U32"))
        cast = dict(arg={"Copy": 0}, to="U8", wrapping=False)
        switch = dict(scrutinee={"Copy": 2}, arms=[
            dict(pattern={"Some": 3}, body=block({"Return": {"value": {"Copy": 3}}})),
            dict(pattern="None", body=block({"Return": {"value": number(7, "U8")}}))])
        ghost = dict(dst=4, value={})
        main = function("main", [U16, U8, {"Option": U8}, U8, {"Seq": U8}],
                        block(bind(0, {"Binary": shift}), {"Ghost": {"Let": ghost}}, bind(1, {"Cast": cast}),
                              bind(2, {"Some": {"Copy": 1}}), {"Switch": switch}), ret=U8)
        main["locals"][4]["ghost"] = True
        program = dict(entry=0, fns=[main])
        term = ("⟨[some ⟨5, [.bind 0 (.binary .shr (.u 16) (.num 256) (.num 8)), .bind 1 (.cast (.u 8) "
                "(.copy 0)), .bind 2 (.someVal (.copy 1)), .switch (.copy 2) 3 [.ret (.copy 3)] "
                "[.ret (.num 7)]]⟩], 0⟩")
        self.assertEqual(translate(raw(program)), term)
        with patch.dict(main["body"][3]["kind"]["Let"], rv="None"):
            self.assertEqual(translate(raw(program)), term.replace(".someVal (.copy 1)", ".use .absent"))
        self.reject(program, [
            (shift, "op", "ShlWrap"), (shift, "rhs", number(8, "U16")), (shift, "lhs", number(0, "U32")),
            (shift, "lhs", number(65536, "U16")), (ghost, "dst", 0), (cast, "wrapping", True),
            (cast, "arg", {"Copy": 4}), (cast, "to", "U16"), (switch, "arms", switch["arms"][::-1]),
            (switch["arms"][0], "pattern", {"Some": 0}), (main["body"][0]["kind"], "extra", True),
        ])

    def test_signed_operands_and_early_return(self):
        division = dict(op="Div", lhs=number(-7, "I32"), rhs=number(2, "I32"))
        compare = dict(op="Lt", lhs={"Copy": 0}, rhs=number(0, "I32"))
        branch = dict(cond={"Copy": 1}, then_block=block({"Return": {"value": number(1, "U8")}}),
                      else_block=[])
        main = function("main", [{"Int": "I32"}, "Bool"],
                        block(bind(0, {"Binary": division}), bind(1, {"Binary": compare}), {"If": branch},
                              {"Return": {"value": number(0, "U8")}}), ret=U8)
        program = dict(entry=0, fns=[main])
        term = ("⟨[some ⟨2, [.bind 0 (.binary .div (.i 32) (.num (-7)) (.num 2)), "
                ".bind 1 (.binary .lt (.i 32) (.copy 0) (.num 0)), "
                ".branch (.copy 1) [.ret (.num 1)] [], .ret (.num 0)]⟩], 0⟩")
        self.assertEqual(translate(raw(program)), term)
        with patch.dict(division, op="Rem", lhs=division["rhs"], rhs=division["lhs"]):
            self.assertIn(".rem (.i 32) (.num 2) (.num (-7))", translate(raw(program)))
        self.reject(program, [(division, "op", "BitOr"), (compare, "rhs", number(0, "U32")),
                              (branch, "cond", {"Copy": 0}), (main, "ret", "Unit")])

    def test_noncanonical_input(self):
        main = function("main", [], block({"Return": {"value": None}}))
        data = raw(dict(entry=0, fns=[main]))
        for bad in (data + b"\n\n", data.replace(b'"entry":0', b'"entry":1,"entry":0'), data[:-1]):
            with self.assertRaises(ValueError):
                translate(bad)


if __name__ == "__main__":
    unittest.main()
