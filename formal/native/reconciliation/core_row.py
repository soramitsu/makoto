"""Translate the reachable, checked reconciliation Core to executable Lean.

This is a small trusted interpreter of the *actual* artifact. It is separate
from source.project's exact syntax check and performs no proof search. It
symbolically executes register copies, operands and writes, leaving decisions,
arithmetic faults and all checked calls in the generated definitions. The
caller must independently verify the package, signatures, types and Core pin.
"""
from dataclasses import dataclass
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from core_binding import encoded, run_checker

if __package__:
    from . import source
else:
    import source

FIELDS = ("m", "sh sl", "ch cl", "wh wl", "p", "qh ql", "ph pl")
COLUMNS = ("kind", "scheduled", "collected", "waived", "count",
           "assessedCount", "assessedFee", "flags")
ROW = ("r.k.toNat", "r.s", "r.c", "r.w", "r.n", "r.ac", "r.af", "r.f.toNat")


def require(condition, message):
    if not condition:
        raise ValueError("Core translation: " + message)


def one(value):
    require(type(value) is dict and len(value) == 1, "expected one constructor")
    return next(iter(value.items()))


def totals(var):
    def get(field):
        if " " in field:
            return tuple(get(limb) for limb in field.split())
        return f"{var}.{field}"
    return tuple(map(get, FIELDS))


def flatten(values):
    return "⟨" + ", ".join(x for f in values for x in (f if isinstance(f, tuple) else [f])) + "⟩"


def select(test, yes, no):
    return f"(if {test} then\n  {yes} else\n  {no})"


@dataclass(frozen=True)
class Column:
    length: str
    value: str


@dataclass(frozen=True)
class Checked:
    column: Column
    index: str


def operand(env, obj):
    tag, value = one(obj)
    if tag == "Copy":
        require(type(value) is int and value in env, "read of unknown local")
        return env[value]
    require(tag == "Const" and set(value) == {"Int"}, "expected integer or copy")
    ty, digits = value["Int"]["ty"], value["Int"]["value"]
    require(ty in ("U8", "U64", "Usize") and digits == str(int(digits)) and
            0 <= int(digits) < (256 if ty == "U8" else 1 << 64), "integer width")
    if ty == "U8":
        return digits  # byte operations here are comparisons and nonexpanding div/rem
    if int(digits) == 2**64 - 1:
        return "top"
    return f"({digits} : Word)"


def local(place):
    require(place["proj"] == [] and type(place["local"]) is int, "expected a local place")
    return place["local"]


def load(env, place):
    obj = env[place["local"]]
    if not place["proj"]:
        return obj
    require(len(place["proj"]) == 1, "nested projection")
    kind, n = one(place["proj"][0])
    if kind == "Field" and isinstance(obj, tuple):
        require(type(n) is int and 0 <= n < len(obj), "invalid field")
        return obj[n]
    require(kind == "Index" and isinstance(obj, Column)
            and env.get(n) == Checked(obj, "i"), "read without matching bound")
    return obj.value


def evaluate(env, rv):
    """Return a value and any precondition that must hold at its instruction."""
    if rv == "None":
        return "none", None
    kind, payload = one(rv)
    if kind == "Load":
        return load(env, payload), None
    if kind == "Len":
        return env[local(payload)].length, None
    if kind == "Cast":
        require(payload["to"] == "U64" and payload["wrapping"] is False, "unchecked cast")
        return operand(env, payload["arg"]), None  # Usize and U64 both have 64 bits
    if kind == "Use":
        return operand(env, payload), None
    if kind == "Unary":
        require(payload["op"] == "Not", "unmodelled unary op")
        return f"¬({operand(env, payload['arg'])})", None
    if kind == "Struct":
        require(payload["ty"] in (0, 3) and len(payload["fields"]) == 2, "struct")
        return tuple(operand(env, x) for x in payload["fields"]), None
    if kind == "Some":
        hi, lo = operand(env, payload)
        return f"(some ({hi}, {lo}))", None
    require(kind == "Binary", "unsupported rvalue")
    x, y = (operand(env, payload[field]) for field in ("lhs", "rhs"))
    op = payload["op"]
    if op == "Add":
        return f"({x} + {y})", f"{x}.toNat + {y}.toNat < 2^64"
    if op == "Sub":
        return f"({x} - {y})", f"{y} ≤ {x}"
    if op in ("Div", "Rem"):
        require(y.isdecimal() and 0 < int(y) < 256, "zero or unknown byte divisor")
        sign = "/" if op == "Div" else "%"
        return f"({x} {sign} {y})", None
    if op == "Lt":
        return f"{x}.toNat < {y}.toNat", None
    require(op in ("Le", "Gt", "Eq", "Ne"), "unknown binary op")
    sign = "≤" if op in ("Le", "Gt") else "="
    expr = f"{x} {sign} {y}"
    return (f"¬({expr})" if op in ("Gt", "Ne") else expr), None


def assign(env, place, val):
    j = place["local"]
    if not place["proj"]:
        env[j] = val
    else:
        require(len(place["proj"]) == 1 and isinstance(env[j], tuple), "assignment place")
        tag, k = one(place["proj"][0])
        record = list(env[j])
        require(tag == "Field" and type(k) is int and 0 <= k < len(record), "write field")
        record[k] = val
        env[j] = tuple(record)


def sites(block):
    """Index executable instructions without traversing proof annotations."""
    for stmt in block:
        tag, obj = one(stmt["kind"])
        if tag == "Ghost":
            continue
        site = stmt["site"]
        require(type(site) is int and site >= 0, "invalid site number")
        yield site, stmt["kind"]
        if tag == "If":
            yield from sites(obj["then_block"])
            yield from sites(obj["else_block"])
        elif tag == "Switch":
            for arm in obj["arms"]:
                yield from sites(arm["body"])
        elif tag == "While":
            yield from sites(obj["head"])
            yield from sites(obj["body"])


class Translation:
    def __init__(self, program):
        def lookup(name):
            ids = [i for i, fn in enumerate(program["fns"])
                   if fn["name"] == {"module": "reconciliation", "name": name}]
            require(len(ids) == 1, "missing or duplicate definition")
            return ids[0]
        self.add = lookup("add_wide")
        self.row = lookup("record_one")
        self.batch = lookup("record_batch")
        self.program = program
        self.visited = set()
        self.bounds = set()
        self.loop = None

    def run(self, fn, env, block, end=None):
        if not block:
            require(end is not None, "no explicit return")
            return end(env)
        stmt, *rest = block
        tag, obj = one(stmt["kind"])
        site = stmt["site"]

        def resume():
            return self.run(fn, env, rest, end)

        if tag == "Ghost":
            return resume()
        self.visited.add((fn, site))
        if tag == "Let":
            result, guard = evaluate(env, obj["rv"])
            env[obj["dst"]] = result
            return select(guard, resume(), "none") if guard else resume()
        if tag == "Assign":
            assign(env, obj["place"], operand(env, obj["src"]))
            return resume()
        if tag == "If":
            return select(operand(env, obj["cond"]),
                          self.run(fn, env.copy(), obj["then_block"] + rest, end),
                          self.run(fn, env.copy(), obj["else_block"] + rest, end))
        if tag == "Return":
            value = operand(env, obj["value"])
            if fn == self.add:
                return f"(some {value})"
            if fn == self.row:
                return f"(some ({flatten(env[0])}, {value}))"
            accepted, code = value
            return f"(some (.ret ⟨{flatten(env[0])}, {accepted}, {code}⟩))"
        if tag == "Call":
            args = obj["args"]
            if fn == self.row and obj["callee"] == {"Fn": self.add}:
                require(len(args) == 2, "wide call arity")
                (hi, lo), value = (operand(env, a["Value"]) for a in args)
                env[obj["dst"]] = f"(coreAdd {hi} {lo} {value})"
                # The match propagates a checked fault from the call. It must
                # consume exactly that result before any intervening effects.
                use = rest[0]["kind"].get("Let") if rest else None
                switch = rest[1]["kind"].get("Switch") if len(rest) > 1 else None
                require(use and switch and use["rv"] == {"Use": {"Copy": obj["dst"]}}
                        and switch["scrutinee"] == {"Copy": use["dst"]},
                        "wide result not consumed immediately")
                return resume()
            require(fn == self.batch and obj["callee"] == {"Fn": self.row}
                    and len(args) == 9, "unrecognised call")
            target = local(args[0]["Mut"])
            before = flatten(env[target])
            values = [operand(env, a["Value"]) for a in args[1:]]
            for j in (0, 7):
                values[j] = f"BitVec.ofNat 8 {values[j]}"
            row = "⟨" + ", ".join(values) + "⟩"
            env[target] = totals("next")
            env[obj["dst"]] = "code"
            return f"(callRow (coreRecord {before} {row}) (fun next code =>\n  {resume()}))"
        if tag == "Switch":
            one_arm, some_arm = obj["arms"]
            require(one_arm["pattern"] == "None" and set(some_arm["pattern"]) == {"Some"},
                    "unsupported option match")
            wide = f"pair{site}"
            inside = env.copy()
            inside[some_arm["pattern"]["Some"]] = (wide + ".1", wide + ".2")
            none = self.run(fn, env.copy(), one_arm["body"] + rest, end)
            some = self.run(fn, inside, some_arm["body"] + rest, end)
            return (f"(matchWide {operand(env, obj['scrutinee'])} {none}\n"
                    f"  (fun {wide} => {some}))")
        if tag == "BoundsCheck":
            column = env[local(obj["place"])]
            index = operand(env, obj["index"])
            require(isinstance(column, Column) and index == "i", "unproved checked index")
            self.bounds.add(site)
            env[obj["dst"]] = Checked(column, index)
            return select(f"{index}.toNat < {column.length}.toNat", resume(), "none")
        require(tag == "While" and fn == self.batch and self.loop is None,
                "unsupported statement or additional loop")
        self.loop = (env.copy(), obj, rest)
        return self.guard(env, "entry")

    def guard(self, env, mode):
        before, loop, tail = self.loop
        def test(locals_):
            def finish(after):
                # Only two mutable locals are carried. A backedge must
                # preserve the original caller and all loop-invariant values.
                require(all(after[k] == v for k, v in before.items()
                            if k not in (self.acc, self.index, 0)), "changed loop invariant")
                orig = "caller" if mode != "entry" else "t"
                require(after[0] == totals(orig), "premature writeback")
                return f"(some (.more {after[self.index]} {flatten(after[self.acc])}))"
            if mode == "iteration":
                yes = self.run(self.batch, locals_.copy(), loop["body"],
                               lambda after: self.guard(after, "back"))
            else:
                yes = finish(locals_)
            return select(operand(locals_, loop["cond"]), yes,
                          self.run(self.batch, locals_.copy(), tail))
        return self.run(self.batch, env, loop["head"], test)

    def translate(self):
        fs = self.program["fns"]
        [self.acc] = [i for i, v in enumerate(fs[self.batch]["locals"])
                      if v["mutable"] and v["ty"] == {"Struct": 1}]
        [self.index] = [i for i, v in enumerate(fs[self.batch]["locals"])
                        if v["mutable"] and v["ty"] == {"Int": "Usize"}]
        parts = {}
        for name, fid, args in [
            ("ADD", self.add, [("hi", "lo"), "v"]),
            ("ROW", self.row, [totals("t"), *ROW]),
            ("ENTRY", self.batch, [totals("t"), *(
                Column(f"n.{name}", val) for name, val in zip(COLUMNS, ROW))]),
        ]:
            keys = [arg["local"] for arg in fs[fid]["params"]]
            require(keys == list(range(len(args))), "unexpected argument layout")
            parts[name] = self.run(fid, dict(zip(keys, args)), fs[fid]["body"])
        require(self.loop is not None, "missing loop")
        env = self.loop[0].copy()
        env[0], env[self.acc], env[self.index] = totals("caller"), totals("t"), "i"
        parts["ITERATION"] = self.guard(env, "iteration")
        require(len(self.bounds) == 8, "incomplete per-column bounds")
        expected = [(fn, site) for fn in (self.add, self.row, self.batch)
                    for site, _ in sites(fs[fn]["body"])]
        require(self.visited == set(expected) and len(expected) == len(self.visited),
                "unvisited or duplicate executable site")
        return parts


def translation_controls(translation, original):
    """Keep translation independent of the mutation plan and Lean renderer."""
    checker = "reconciliation/baseline_checks"
    doc = source.canonical(translation.program)
    ids = [translation.add, translation.row, translation.batch]
    plan = json.loads(run_checker(checker, ["translate"], [doc, encoded(ids)]))
    rejected, trees = [], {}
    for name, target, start, stop, value in plan:
        changed = Translation(json.loads(doc[:start] + value.encode() + doc[stop:]))
        if target in original:
            altered = changed.translate()[target]
            require(altered != original[target], "unchanged interpretation")
            trees[name] = altered
        else:
            try:
                changed.translate()
            except ValueError as exc:
                if target not in str(exc):
                    raise
                rejected.append(name)
            else:
                raise ValueError("accepted changed Core " + name)
    require(len(rejected) == 5 and len(trees) == 8, "incomplete translation controls")
    header = Path(__file__).with_name("CoreControls.lean.in").read_bytes()
    code = run_checker(checker, ["examples"], [encoded(trees), header]).decode()
    return code, {"structural": rejected, "semantic": list(trees)}


def generate(package: Path, controls: bool):
    raw = (package / "target" / "release" / source.PACKAGE).read_bytes()
    program = json.loads(raw)
    translation = Translation(program)
    parts = translation.translate()
    report = {
        "core": source.digest("core", raw),
        "sites": {
            program["fns"][fid]["name"]["name"]: sum(fn == fid for fn, _ in translation.visited)
            for fid in (translation.add, translation.row, translation.batch)
        },
        "bounds_checks": len(translation.bounds),
    }
    parts["CONTROLS"] = ""
    if controls:
        parts["CONTROLS"], report["controls"] = translation_controls(translation, parts)
    code = Path(__file__).with_name("CoreRow.lean.in").read_text(encoding="utf-8")
    for key, value in parts.items():
        token = "@" + key + "@"
        require(code.count(token) == 1, f"expected one {token} in template")
        code = code.replace(token, value)
    return code, report
