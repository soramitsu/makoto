"""Project admitted Core for the seven stdout programs into Windows.Writer.

Recheck the types, effects and whole-root loans erased by the projection.
Preserve function and local numbering, including holes for tests and ghost
locals. Lean rechecks the projection independently on the released tree.
"""

from core_translate import (array, at, fields, function_table, one, require,
                            signature as intrinsic_signature, statement_kind)


WIDTH = {"U8": 8, "U16": 16, "U32": 32, "U64": 64, "Usize": 64, "I32": 32, "I64": 64}
OPS = {"Add": "add", "Sub": "sub", "Div": "div", "Rem": "rem", "Eq": "eq", "Lt": "lt", "Gt": "gt",
       "BitAnd": "band", "BitOr": "bor", "BitXor": "bxor", "Shl": "shl", "Shr": "shr"}
PRINT = {"PrintBool": ("boolean", "Bool"), "PrintInt": ("signed", "I64"), "PrintUint": ("unsigned", "U64")}


def unwrap(node, tag):
    actual, value = one(node)
    require(actual == tag, tag)
    return value


def machine_type(name):
    return f"(.{name[0].lower()} {WIDTH[name]})"


def typ(node):
    if node in ("Bool", "Unit"):
        return node
    tag, data = one(node)
    if tag == "Int":
        require(data in WIDTH, "integer type")
        return data
    if tag == "Array":
        require(isinstance(data, list), "array type")
        item, n = data
        elem = unwrap(item, "Int")
        require(type(n) is int and 0 <= n < 2**32 and elem in WIDTH, "array type")
        return (tag, elem, n)
    elem = unwrap(data, "Int")
    require(tag in ("Slice", "Option") and elem in WIDTH, "type")
    return (tag, elem)


def is_kind(ty, *kinds):
    return isinstance(ty, tuple) and ty[0] in kinds


def option(i):
    return "none" if i is None else f"(some {i})"


def signature(fn):
    if fn["test"]:
        require(fn["intrinsic"] is None, "test intrinsic")
        return None
    if fn["intrinsic"] is not None:
        intrinsic_signature(fn)
        require(all(local["mutable"] is False for local in fn["locals"]), "intrinsic parameters")
        require(fn["intrinsic"] in (*PRINT, "PrintStr", "Println"), "writer intrinsic")
        return None
    require(isinstance(fn["body"], list) and fn["effects"] in ([], ["Io"]), "signature")
    types = []
    for local in fn["locals"]:
        require(type(local["mutable"]) is bool, "mutability")
        if local["ghost"] is True:
            types.append(None)
        else:
            ty = typ(local["ty"])
            require(local["ghost"] is False and ty != "Unit", "local")
            types.append(ty)
    for i, param in enumerate(fn["params"]):
        fields(param, "local", "mode")
        require(type(param["local"]) is int and param["local"] == i, "parameter order")
        ty = at(types, i)
        modes = ("Ref", "RefMut") if is_kind(ty, "Slice") else ("Value", "RefMut")
        require(ty is not None and param["mode"] in modes and not fn["locals"][i]["mutable"], "parameter")
    require(not any(is_kind(t, "Slice") for t in types[len(fn["params"]):]), "unbound slice")
    require(not is_kind(typ(fn["ret"]), "Slice"), "slice return")
    return types


class Function:
    def __init__(self, fns, types, i):
        self.fns = fns
        self.types = types
        self.locals = types[i]
        self.fn = fns[i]
        self.result = typ(fns[i]["ret"])

    def local(self, index):
        ty = at(self.locals, index)
        require(ty is not None, "ghost local in execution")
        return ty

    def binding(self, index):
        ty = self.local(index)
        require(index >= len(self.fn["params"]), "binding over parameter")
        return ty

    def check_write(self, index):
        params = self.fn["params"]
        writable = (params[index]["mode"] == "RefMut" if index < len(params)
                    else self.fn["locals"][index]["mutable"])
        require(writable, "write through immutable root")

    def operand(self, node):
        tag, v = one(node)
        if tag == "Copy":
            ty = self.local(v)
            require(not is_kind(ty, "Slice"), "slice copy")
            return ty, f"(.copy {v})"
        require(tag == "Const", "operand")
        tag, v = one(v)
        if tag == "Bool":
            require(type(v) is bool, "boolean literal")
            return "Bool", f"(.flag {str(v).lower()})"
        require(tag == "Int", "constant")
        fields(v, "ty", "value")
        ty, text = v["ty"], v["value"]
        require(isinstance(text, str) and 1 <= len(text) <= 20, "integer spelling")
        n, modulus = int(text), 2 ** WIDTH[ty]
        low = -modulus // 2 if ty.startswith("I") else 0
        require(str(n) == text and low <= n < low + modulus, "integer range")
        return ty, f"(.num ({n}))" if n < 0 else f"(.num {n})"

    def atom(self, node, expected):
        ty, value = self.operand(node)
        require(ty == expected, "operand type")
        return value

    def place(self, node):
        fields(node, "local", "proj")
        root = node["local"]
        ty = self.local(root)
        if node["proj"] == []:
            return root, None, ty
        proj, = node["proj"]
        idx = unwrap(proj, "Index")
        require(is_kind(ty, "Array", "Slice") and self.local(idx) == "Usize", "indexed place")
        return root, idx, ty[1]

    def buffer(self, node):
        root, idx, ty = self.place(node)
        require(idx is None and is_kind(ty, "Array", "Slice"), "buffer")
        return root

    def rhs(self, node, expected):
        if node == "None":
            require(is_kind(expected, "Option"), "None type")
            return ".use .absent"
        tag, v = one(node)
        if tag == "Use":
            return f".use {self.atom(v, expected)}"
        if tag == "Some":
            require(is_kind(expected, "Option"), "Some type")
            return f".someVal {self.atom(v, expected[1])}"
        if tag == "Load":
            root, idx, ty = self.place(v)
            require(ty == expected and not is_kind(ty, "Slice"), "load")
            return f".load {root} {option(idx)}"
        if tag == "Len":
            require(expected == "Usize", "length type")
            return f".len {self.buffer(v)}"
        if tag == "Array":
            require(is_kind(expected, "Array") and isinstance(v, list) and len(v) == expected[2], "array")
            return ".array " + array(self.atom(x, expected[1]) for x in v)
        if tag == "Repeat":
            fields(v, "elem", "len")
            require(is_kind(expected, "Array") and type(v["len"]) is int and v["len"] == expected[2], "repeat")
            return f'.repeatVal {expected[2]} {self.atom(v["elem"], expected[1])}'
        if tag == "Cast":
            fields(v, "arg", "to", "wrapping")
            source, atom = self.operand(v["arg"])
            require(v["wrapping"] is False and v["to"] == expected and source in WIDTH, "cast")
            return f".cast {machine_type(expected)} {atom}"
        require(tag == "Binary", "rvalue")
        fields(v, "op", "lhs", "rhs")
        op = OPS[v["op"]]
        ty, left = self.operand(v["lhs"])
        result = "Bool" if op in ("eq", "lt", "gt") else ty
        require(ty in WIDTH and expected == result, "binary type")
        if op in ("band", "bor", "bxor", "shl", "shr"):
            require(ty.startswith("U"), "signed bit operation")
        right = self.atom(v["rhs"], "U32" if op in ("shl", "shr") else ty)
        return f".binary .{op} {machine_type(ty)} {left} {right}"

    def intrinsic(self, name, args):
        if name == "Println":
            require(not args, "println arguments")
            return ".bytes [10]"
        arg, = args
        value = unwrap(arg, "Value")
        if name == "PrintStr":
            data = unwrap(unwrap(value, "Const"), "Bytes")
            require(isinstance(data, list) and all(type(x) is int and 0 <= x < 256 for x in data), "string")
            return f".bytes {data}"
        mode, ty = PRINT[name]
        return f".print .{mode} {self.atom(value, ty)}"

    def call(self, v):
        fields(v, "callee", "dst", "args", "ghost_args")
        target = unwrap(v["callee"], "Fn")
        fn = at(self.fns, target)
        require(not fn["test"] and v["ghost_args"] == [] and isinstance(v["args"], list), "call")
        require(not fn["effects"] or self.fn["effects"] == ["Io"], "callee effects")
        dst = v["dst"]
        require(("Unit" if dst is None else self.binding(dst)) == typ(fn["ret"]), "call result")
        if fn["intrinsic"] is not None:
            return self.intrinsic(fn["intrinsic"], v["args"])
        # A mutable argument excludes all other accesses, including a
        # by-value Copy of its root, in either argument order.
        args, accesses, exclusive = [], set(), set()
        for param, arg in zip(fn["params"], v["args"], strict=True):
            actual, value = one(arg)
            formal = self.types[target][param["local"]]
            mode = param["mode"]
            if mode == "Value":
                require(actual == "Value", "value argument")
                args.append(".value " + self.atom(value, formal))
                if "Copy" in value:
                    require(value["Copy"] not in exclusive, "copy from exclusive root")
                    accesses.add(value["Copy"])
                continue
            tag = "Mut" if mode == "RefMut" else "Shared"
            require(actual == tag, "argument mode")
            root, idx, ty = self.place(value)
            require(idx is None and root not in exclusive, "overlapping or projected loan")
            if mode == "RefMut":
                self.check_write(root)
                require(root not in accesses, "overlapping exclusive loan")
                exclusive.add(root)
            accesses.add(root)
            if is_kind(formal, "Slice"):
                require(is_kind(ty, "Array", "Slice") and formal[1] == ty[1], "slice argument")
            else:
                require(ty == formal, "reference type")
            args.append(f".{tag.lower()} {root}")
        return f".call {option(dst)} {target} {array(args)}"

    def statement(self, node):
        tag, v = statement_kind(node)
        if tag == "Ghost":
            kind, payload = one(v)
            if kind == "Let":
                fields(payload, "dst", "value")
                require(at(self.locals, payload["dst"]) is None, "ghost destination")
            else:
                require(kind == "LemmaCall", "ghost statement")
                fields(payload, "lemma", "args")
                require(type(payload["lemma"]) is int and payload["lemma"] >= 0
                        and isinstance(payload["args"], list), "lemma call")
            return None
        if tag == "Let":
            fields(v, "dst", "rv")
            dst = v["dst"]
            return f'.bind {dst} ({self.rhs(v["rv"], self.binding(dst))})'
        if tag == "BoundsCheck":
            fields(v, "dst", "place", "index")
            require(self.binding(v["dst"]) == "Usize", "checked index")
            return f'.check {v["dst"]} {self.buffer(v["place"])} {self.atom(v["index"], "Usize")}'
        if tag == "Assign":
            fields(v, "place", "src")
            root, idx, ty = self.place(v["place"])
            self.check_write(root)
            require(not is_kind(ty, "Slice"), "whole slice assignment")
            return f'.assign {root} {option(idx)} {self.atom(v["src"], ty)}'
        if tag == "Call":
            return self.call(v)
        if tag == "If":
            fields(v, "cond", "then_block", "else_block")
            return (f'.branch {self.atom(v["cond"], "Bool")} '
                    f'{self.block(v["then_block"])} {self.block(v["else_block"])}')
        if tag == "While":
            fields(v, "head", "cond", "body", "invariants", "decreases")
            require(isinstance(v["invariants"], list) and isinstance(v["decreases"], list), "loop specification")
            return f'.loop {self.block(v["head"])} {self.atom(v["cond"], "Bool")} {self.block(v["body"])}'
        if tag == "Switch":
            fields(v, "scrutinee", "arms")
            some, none = v["arms"]
            fields(some, "pattern", "body")
            fields(none, "pattern", "body")
            binder = unwrap(some["pattern"], "Some")
            ty, atom = self.operand(v["scrutinee"])
            require(none["pattern"] == "None" and ty == ("Option", self.binding(binder)), "switch")
            return f'.switch {atom} {binder} {self.block(some["body"])} {self.block(none["body"])}'
        if tag == "Return":
            fields(v, "value")
            if v["value"] is None:
                require(self.result == "Unit", "empty return")
                return ".ret .unit"
            return f'.ret {self.atom(v["value"], self.result)}'
        raise ValueError(f"unsupported Core statement {tag}")

    def block(self, body):
        require(isinstance(body, list), "block")
        return array(s for s in map(self.statement, body) if s is not None)


def translate(raw: bytes) -> str:
    """Return a Windows.Writer.Program for canonical Core or emit-core output."""
    try:
        fns, entry = function_table(raw)
        main = at(fns, entry)
        require(main["test"] is False and main["intrinsic"] is None and main["params"] == []
                and main["name"] == {"module": "main", "name": "main"}
                and typ(main["ret"]) in ("Unit", "U8"), "entry")
        types = list(map(signature, fns))
        terms = []
        for i, fn in enumerate(fns):
            if types[i] is None:
                terms.append("none")
            else:
                body = Function(fns, types, i).block(fn["body"])
                terms.append(f"some ⟨{len(types[i])}, {body}⟩")
        return f"⟨{array(terms)}, {entry}⟩"
    except (TypeError, KeyError, IndexError) as exc:
        raise ValueError(f"malformed or unsupported Core: {exc}") from exc
