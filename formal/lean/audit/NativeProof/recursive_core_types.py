"""Decode the Core types, implicit domains and off-domain results of signed recursive functions."""
import re


def identifier(value):
    if not isinstance(value, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", value):
        raise ValueError(f"invalid identifier in Core type: {value!r}")
    return value


def conjunction(parts):
    terms = [part for part in parts if part is not None]
    if not terms:
        return None
    result = terms.pop()
    for term in reversed(terms):
        result = f"({term} ∧ {result})"
    return result


def split_type(ty):
    if isinstance(ty, str) and ty in ("Unit", "Bool", "MathInt", "MathNat"):
        return ty, None
    if not isinstance(ty, dict) or len(ty) != 1:
        raise ValueError(f"invalid Core type: {ty!r}")
    tag, value = next(iter(ty.items()))
    if tag == "Int":
        limits(value)
    elif tag == "Array":
        if (not isinstance(value, list) or len(value) != 2 or type(value[1]) is not int
                or not 0 <= value[1] <= 0xffffffff):
            raise ValueError(f"invalid Core array length: {value!r}")
    elif tag not in ("Struct", "Enum", "Seq", "Slice", "Option"):
        raise ValueError(f"unsupported Core type: {tag}")
    return tag, value


def limits(word):
    if word == "Usize":
        return 0, 2**64-1
    if not isinstance(word, str) or not re.fullmatch(r"[UI](8|16|32|64)", word):
        raise ValueError(f"invalid Core machine integer: {word!r}")
    width = int(word[1:])
    return (0, 2**width-1) if word[0] == "U" else (-2**(width-1), 2**(width-1)-1)


def binder(expr, depth):
    name = f"mkWf{depth}"
    while re.search(r"(?<![A-Za-z0-9_])" + name + r"(?![A-Za-z0-9_])", expr):
        name += "_"
    return name


class Types:
    def __init__(self, program):
        self.table = program["types"]
        if not isinstance(self.table, list):
            raise ValueError("missing Core type table")

    def decl(self, tag, i):
        if type(i) is not int or not 0 <= i < len(self.table):
            raise ValueError(f"invalid Core type slot: {i!r}")
        entry = self.table[i]
        if not isinstance(entry, dict) or set(entry) != {tag}:
            raise ValueError(f"Core slot {i} is not a {tag}")
        d = entry[tag]
        name = d["name"]
        qualified = f"MakotoPkg.m_{identifier(name['module'])}.T_{identifier(name['name'])}"
        return d, qualified

    def fields(self, ty):
        tag, i = split_type(ty)
        if tag != "Struct":
            raise ValueError("field access requires a Core structure")
        d, _ = self.decl(tag, i)
        entries = [(f"f_{identifier(f['name'])}", f["ty"]) for f in d["fields"]]
        if len(entries) != len({n for n, _ in entries}):
            raise ValueError("duplicate Core structure field")
        return entries

    def carrier(self, ty):
        """Data carriers apply to parameters, fields and container elements."""
        tag, value = split_type(ty)
        if tag in ("MathInt", "MathNat", "Int"):
            return "Int"
        if tag in ("Unit", "Bool"):
            return tag
        if tag in ("Struct", "Enum"):
            return self.decl(tag, value)[1]
        inner = value[0] if tag == "Array" else value
        c = self.carrier(inner)
        return ("Option" if tag == "Option" else "List") + " " + (f"({c})" if " " in c else c)

    def lean(self, ty):
        """The result of a Boolean specification function is a proposition."""
        return "Prop" if ty == "Bool" else self.carrier(ty)

    def default(self, ty, *, predicate=True, seen=()):
        tag, value = split_type(ty)
        if tag in ("MathInt", "MathNat", "Int"):
            return "(0 : Int)"
        if tag == "Bool":
            return "False" if predicate else "false"
        if tag == "Unit":
            return "()"
        if tag in ("Array", "Slice", "Seq", "Option"):
            return f"({'none' if tag == 'Option' else '[]'} : {self.carrier(ty)})"
        d, name = self.decl(tag, value)
        if tag == "Enum":
            if not d["variants"]:
                raise ValueError("Core enum has no default variant")
            return name + ".v_" + identifier(d["variants"][0])
        if value in seen:
            raise ValueError("cyclic Core structure default")
        entries = [n + " := " + self.default(t, predicate=False, seen=(*seen, value))
                   for n, t in self.fields(ty)]
        return "({" + ", ".join(entries) + "} : " + name + ")"

    def wf(self, ty, expression, depth=0, seen=()):
        tag, value = split_type(ty)
        x = f"({expression})"
        if tag in ("Unit", "Bool", "MathInt", "Enum"):
            self.carrier(ty)
            return None
        if tag == "Int":
            lo, hi = limits(value)
            return f"(({lo} : Int) ≤ {x} ∧ {x} ≤ ({hi} : Int))"
        if tag == "MathNat":
            return f"((0 : Int) ≤ {x})"
        if tag == "Struct":
            if value in seen:
                raise ValueError("cyclic Core structure domain")
            return conjunction(self.wf(t, f"{x}.{f}", depth, (*seen, value)) for f, t in self.fields(ty))
        i = binder(expression, depth)
        if tag == "Option":
            body = self.wf(value, i, depth+1, seen)
            return f"(∀ {i} : {self.carrier(value)}, {x} = some {i} → {body})" if body else None
        elem = value[0] if tag == "Array" else value
        length = f"(Makoto.Seq.len {x})"
        stop = f"({value[1]} : Int)" if tag == "Array" else length
        body = self.wf(elem, f"Makoto.Seq.get {x} {i}", depth+1, seen)
        quant = f"(∀ {i} : Int, (0 : Int) ≤ {i} → {i} < {stop} → {body})" if body else None
        if tag == "Array":
            return conjunction([f"({length} = {stop})", quant])
        if tag == "Slice":
            cap = 64*1024*1024 if elem == {"Int": "U8"} else 65535
            return conjunction([f"((0 : Int) ≤ {length})", f"({length} ≤ ({cap} : Int))", quant])
        return quant
