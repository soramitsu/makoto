"""Project proof-admitted canonical Core into the Windows.Source byte fragment.

The frontend validates binding, ownership and contracts. This adapter checks
the executable forms and types it erases. It emits only fixed constructors
and validated naturals, preserving function and local indices.
"""

import json


U8, SIZE = {"Int": "U8"}, {"Int": "Usize"}
SLICE, OPTION = {"Slice": U8}, {"Option": U8}
MAX_SCRATCH_BYTES = 64 * 1024 * 1024  # makoto-core/src/exec.rs
BUILTINS = {
    "PrintInt": ("print_int", [{"Int": "I64"}], "Unit"),
    "PrintUint": ("print_uint", [{"Int": "U64"}], "Unit"),
    "PrintBool": ("print_bool", ["Bool"], "Unit"),
    "PrintStr": ("print_str", [], "Unit"),
    "Println": ("println", [], "Unit"),
    "ReadByte": ("read_byte", [], OPTION),
}
ARITHMETIC = {
    "Add": ("add8", U8),
    "AddWrap": ("addWrap8", U8),
    "SubWrap": ("subWrap8", U8),
    "Sub": ("sub", SIZE),
}


def require(ok, what):
    if not ok:
        raise ValueError(f"unsupported Core {what}")


def fields(obj, *names):
    require(isinstance(obj, dict) and obj.keys() == set(names), "fields")


def one(node):
    require(isinstance(node, dict) and len(node) == 1, "variant")
    return next(iter(node.items()))


def at(items, index):
    require(type(index) is int and 0 <= index < len(items), "index")
    return items[index]


def array(items):
    return "[" + ", ".join(items) + "]"


def function_table(raw):
    program = json.loads(raw)
    canonical = json.dumps(program, ensure_ascii=False, allow_nan=False,
                           sort_keys=True, separators=(",", ":")).encode()
    require(raw.removesuffix(b"\n") == canonical, "encoding")
    require(isinstance(program, dict) and program.keys() <= {
        "consts", "entry", "examples", "files", "fns", "lemmas", "package", "spec_fns", "types"
    } and program.get("consts", []) == [] and program.get("types", []) == [], "program fields")
    fns, entry = program["fns"], program["entry"]
    require(isinstance(fns, list), "function table")
    for fn in fns:
        require(isinstance(fn, dict) and fn.keys() <= {
            "name", "params", "locals", "effects", "ret", "intrinsic", "body",
            "test", "span", "requires", "ensures", "decreases", "public"
        }, "function fields")
        require(type(fn["test"]) is bool, "test flag")
        require(isinstance(fn["locals"], list) and isinstance(fn["params"], list), "declarations")
        for local in fn["locals"]:
            require(isinstance(local, dict) and local.keys() <= {"ty", "ghost", "mutable", "origin", "span"},
                    "local fields")
    return fns, entry


def statement_kind(node):
    require(isinstance(node, dict) and node.keys() <= {"kind", "site", "span"}, "statement fields")
    return one(node["kind"])


def signature(fn):
    require(fn["test"] is False, "test function")
    types = [local["ty"] for local in fn["locals"]]
    require(all(local["ghost"] is False for local in fn["locals"]), "ghost local")
    for i, param in enumerate(fn["params"]):
        fields(param, "local", "mode")
        require(type(param["local"]) is int and param["local"] == i, "parameter order")
    if fn["intrinsic"] is not None:
        name, args, result = BUILTINS[fn["intrinsic"]]
        require(fn["body"] is None and fn["name"] == {"module": "@builtin", "name": name}
                and types == args and fn["ret"] == result and fn["effects"] == ["Io"]
                and fn["params"] == [dict(local=i, mode="Value") for i in range(len(args))], "intrinsic")
    else:
        require(fn["ret"] == U8 and isinstance(fn["body"], list) and fn["effects"] in ([], ["Io"]),
                "function signature")
        require(all(t in (U8, SIZE, SLICE, OPTION, "Bool") for t in types), "local type")
        for param in fn["params"]:
            ty = at(types, param["local"])
            require(ty in (U8, SIZE, SLICE) and param["mode"] == ("RefMut" if ty == SLICE else "Value"),
                    "parameter")
        require(SLICE not in types[len(fn["params"]):], "nonparameter slice")
    return types


class Function:
    def __init__(self, fns, types, index):
        self.fns = fns
        self.types = types
        self.locals = types[index]

    def local(self, i, ty):
        require(at(self.locals, i) == ty, "local type")
        return i

    def atom(self, node, expected):
        tag, value = one(node)
        if tag == "Copy":
            return f"(.copy {self.local(value, expected)})"
        require(tag == "Const" and one(value)[0] == "Int" and expected in (U8, SIZE), "operand")
        literal = value["Int"]
        fields(literal, "ty", "value")
        spelling = literal["value"]
        require(isinstance(spelling, str) and 1 <= len(spelling) <= 20, "integer")
        n = int(spelling)
        require(literal["ty"] == expected["Int"] and str(n) == spelling
                and 0 <= n < (256 if expected == U8 else 2**64), "integer")
        return f"(.lit {n})"

    def place(self, node, indexed):
        fields(node, "local", "proj")
        root = self.local(node["local"], SLICE)
        if not indexed:
            require(node["proj"] == [], "projected slice")
            return root
        projection, = node["proj"]
        tag, index = one(projection)
        require(tag == "Index", "projection")
        return f"{root} {self.local(index, SIZE)}"

    def rhs(self, node, expected):
        tag, v = one(node)
        if tag == "Use":
            require(expected in (U8, SIZE), "copy type")
            return f".use {self.atom(v, expected)}"
        if tag == "Load":
            require(expected == U8, "load type")
            return f".load {self.place(v, True)}"
        if tag == "Cast":
            fields(v, "arg", "to", "wrapping")
            require(expected == U8 and v["to"] == "U8" and v["wrapping"] is False, "cast")
            return f'.cast8 {self.atom(v["arg"], SIZE)}'
        require(tag == "Binary", "rvalue")
        fields(v, "op", "lhs", "rhs")
        op = v["op"]
        if op == "Eq":
            tag, lhs = one(v["lhs"])
            require(tag in ("Copy", "Const"), "comparison operand")
            ty = at(self.locals, lhs) if tag == "Copy" else {"Int": lhs["Int"]["ty"]}
            require(expected == "Bool" and ty in (U8, SIZE), "comparison")
            name = "eq"
        else:
            name, ty = ARITHMETIC[op]
            require(expected == ty, "arithmetic type")
        return f'.binary .{name} {self.atom(v["lhs"], ty)} {self.atom(v["rhs"], ty)}'

    def call(self, v):
        fields(v, "callee", "args", "dst", "ghost_args")
        tag, target = one(v["callee"])
        require(tag == "Fn" and v["ghost_args"] == [] and isinstance(v["args"], list), "callee")
        fn = at(self.fns, target)
        dst = self.local(v["dst"], fn["ret"])
        if fn["intrinsic"] is not None:
            require(fn["intrinsic"] == "ReadByte" and not v["args"], "intrinsic call")
            return f".read {dst}"
        args, loans = [], set()
        for arg, param in zip(v["args"], fn["params"], strict=True):
            tag, value = one(arg)
            if param["mode"] == "Value":
                require(tag == "Value", "value argument")
                args.append(".value " + self.atom(value, self.types[target][param["local"]]))
            elif tag == "Scratch":
                require(type(value) is int and 1 <= value <= MAX_SCRATCH_BYTES, "scratch size")
                args.append(f".scratch {value}")
            else:
                require(tag == "Mut", "mutable argument")
                ptr = self.place(value, False)
                require(ptr not in loans, "overlapping loans")
                loans.add(ptr)
                args.append(f".mut {ptr}")
        return f".call {dst} {target} {array(args)}"

    def statement(self, node):
        tag, v = statement_kind(node)
        if tag == "Let":
            fields(v, "dst", "rv")
            dst = v["dst"]
            return f'.bind {dst} ({self.rhs(v["rv"], at(self.locals, dst))})'
        if tag == "BoundsCheck":
            fields(v, "dst", "index", "place")
            dst = self.local(v["dst"], SIZE)
            return f'.check {dst} {self.place(v["place"], False)} {self.atom(v["index"], SIZE)}'
        if tag == "Assign":
            fields(v, "place", "src")
            return f'.store {self.place(v["place"], True)} {self.atom(v["src"], U8)}'
        if tag == "Call":
            return self.call(v)
        if tag == "If":
            fields(v, "cond", "then_block", "else_block")
            return (f'.branch {self.atom(v["cond"], "Bool")} '
                    f'{self.block(v["then_block"])} {self.block(v["else_block"])}')
        if tag == "Switch":
            fields(v, "scrutinee", "arms")
            some, none = v["arms"]
            fields(some, "pattern", "body")
            fields(none, "pattern", "body")
            tag, binder = one(some["pattern"])
            require(tag == "Some" and none["pattern"] == "None", "switch patterns")
            return (f'.switch {self.atom(v["scrutinee"], OPTION)} {self.local(binder, U8)} '
                    f'{self.block(some["body"])} {self.block(none["body"])}')
        if tag == "Return":
            fields(v, "value")
            return f'.ret {self.atom(v["value"], U8)}'
        raise ValueError(f"unsupported Core statement {tag}")

    def block(self, body):
        require(isinstance(body, list), "block")
        return array(map(self.statement, body))


def translate(raw: bytes) -> str:
    """Return a Windows.Source.Program term for canonical Core or emit-core output."""
    try:
        fns, entry = function_table(raw)
        main = at(fns, entry)
        require(main["intrinsic"] is None and main["params"] == []
                and main["name"] == {"module": "main", "name": "main"}, "entry")
        types = list(map(signature, fns))
        terms = []
        for i, fn in enumerate(fns):
            if fn["intrinsic"] is not None:
                terms.append("none")
            else:
                body = Function(fns, types, i).block(fn["body"])
                terms.append(f"some ⟨{len(types[i])}, {body}⟩")
        return f"⟨{array(terms)}, {entry}⟩"
    except (TypeError, KeyError, IndexError) as exc:
        raise ValueError(f"malformed or unsupported Core: {exc}") from exc
