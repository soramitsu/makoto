"""Read C dispatch functions and transport independent Sail observations.

The C reader consumes only tokens in the authenticated translation unit.
Both readers expose the same row shape after resolving the C locals,
labels and branches.
"""
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
import json
from pathlib import Path
import re
import sys

if __package__:
    from . import regenerated_tokens as census, regenerated_binding as rb, sail_preflight as pin
else:
    import regenerated_tokens as census
    import regenerated_binding as rb
    import sail_preflight as pin

check = pin.check
INSTRUCTIONS = ("src/instrs32.sail", "src/instrs64.sail", "src/instrs64_sve.sail",
                "src/instrs64_sme.sail")
ENTRIES = ("A64", "A32", "T32", "T16")


@dataclass(frozen=True)
class Row:
    tag: int
    need: list       # offset, width, value. Zero width denotes the complete opcode.
    avoid: list
    nested: bool     # negated match on a slice of the low five bits
    invalid: list    # mismatching any single bit raises after writing SEE
    target: str
    fields: list
    location: str


def sail(args, inputs):
    # The standalone T16 receipt carries the same launcher and package.
    here = Path(__file__).resolve().parent
    sys.path.insert(0, str(here if (here/"core_binding.py").is_file() else here.parent))
    try:
        from core_binding import run_checker
    finally:
        sys.path.pop(0)
    return json.loads(run_checker("reconciliation/dispatch_clauses",args,inputs))


def source_rows(rows):
    return [Row(**{k:list(map(tuple,v)) if isinstance(v,list) else v for k,v in row.items()})
            for row in rows]


def read_source(root):
    info, _, _ = pin.arm(root,"new")
    names = [name for name,_ in info["inputs"]]
    data = [pin.read(root/name,12 << 20,h) for name,h in info["inputs"]]
    tables, misses, routes = sail(["read"],[json.dumps(names).encode(),*data])
    return ({g:source_rows(rows) for g,rows in tables.items()},misses,
            {g:[(list(map(tuple,tests)),name) for tests,name in rows] for g,rows in routes.items()})


@lru_cache(maxsize=512)
def tokens(text):
    return [s.decode() for s in census.lex(text.encode())]


class Reader:
    def __init__(self, group, body):
        self.group = group
        self.n = 16 if group == "T16" else 32
        self.t = [s.decode("ascii") for s in census.lex(body)]
        self.i, self.cells, self.names = 0, set(), set()
        self.checked = set()

    def eat(self, *pieces):
        for piece in pieces:
            seq = [piece] if piece.isidentifier() else tokens(piece)
            if seq != self.t[self.i:self.i+len(seq)]:
                raise ValueError(f"{self.group} token {self.i} expected {piece!r}, got {self.t[self.i:self.i+8]}")
            self.i += len(seq)

    def at(self, s):
        return self.t[self.i] == s

    def pop(self, pattern):
        token = self.t[self.i]
        check(re.fullmatch(pattern, token), f"{self.group} expected {pattern}, got {token}")
        self.i += 1
        return token

    def fresh(self, pattern=r"z\w+"):
        v = self.pop(pattern)
        check(v not in self.names and v not in {"zSEE", "zmergez3var"} and not rb.SLOT.fullmatch(v.encode()),
              "aliased local "+v)
        self.names.add(v)
        return v

    def decl(self, ty):
        self.eat(ty)
        name = self.fresh()
        self.eat(";")
        return name

    def number(self):
        return int(self.pop(r"0|[1-9][0-9]*|0b[01]+|0x[0-9A-F]+"), 0)

    def scratch(self):
        self.eat("RECREATE(sail_int)(&")
        cell = self.pop("zghz3[0-9]+")
        check(cell not in self.cells, "alias of a global")
        self.cells.add(cell)
        self.eat(");")
        return cell

    def labels(self):
        self.eat("__label__")
        labels = []
        while self.t[self.i].startswith("case_"):
            labels.append(self.fresh("case_[0-9]+"))
            self.eat(",")
        if labels:
            self.finish = self.fresh("finish_match_[0-9]+")
            self.eat(",")
        self.end = self.fresh("end_function_[0-9]+")
        self.eat(",")
        self.exception = self.fresh("end_block_exception_[0-9]+")
        self.eat(";")
        self.ret = self.decl("unit")
        return labels

    def extract(self, opcode):
        v = self.decl("uint64_t")
        self.eat(v, "=(safe_rshift(UINT64_MAX,64-")
        width = self.number()
        self.eat(")&(", opcode, ">>INT64_C(")
        shift = self.number()
        self.eat(")));")
        check(0 < width <= self.n-shift, "invalid shift or mask")
        return v, (64-width, shift)

    def nested(self, dst):
        """The exceptional guard with an inner two-arm pattern match."""
        self.eat("__label__")
        case1 = self.fresh("case_[0-9]+")
        self.eat(",")
        case2 = self.fresh("case_[0-9]+")
        self.eat(",")
        finish = self.fresh("finish_match_[0-9]+")
        self.eat(";")
        lo, first = self.extract(self.word)
        self.eat("{")
        copy = self.decl("uint64_t")
        self.eat(copy, "=", lo, ";")
        hi, second = self.extract(copy)
        check((first, second) == ((59, 0), (62, 3)), "incorrect nested slice")
        result = self.decl("bool")
        self.eat(result, "=(", hi, "==UINT64_C(0b11));if(!(", result, ")){goto", case1, ";}",
                 dst, "=true;goto", finish, ";}", case1, ":;{", dst, "=false;goto", finish,
                 ";}", case2, ":;", finish, ":;")
        return [("match",)]

    def condition(self, dst, post=False):
        """A short circuit, a comparison, a negated match, or the signed SEE test."""
        if self.at("__label__"):
            return self.nested(dst)
        if self.at("{"):
            self.eat("{")
            limit = self.scratch()
            self.eat("CONVERT_OF(sail_int,mach_int)(&", limit, ",INT64_C(")
            tag = self.number()
            self.eat("));", dst, "=lt(zSEE,", limit, ");}")
            return [("see", tag)]
        if self.at("uint64_t"):
            if not post:
                temp, field = self.extract(self.word)
                return [self.compare(dst, temp, field)]
            bits = self.decl("uint64_t")
            self.eat("{")
            bit = self.decl("fbits")
            self.eat(bit, "=(UINT64_C(1)&(", self.word, ">>INT64_C(")
            i = self.number()
            self.eat(")));", bits, "=UINT64_C(0b0);", bits, "=update_fbits(", bits, ",INT64_C(0),",
                     bit, ");}", dst, "=(", bits, "!=UINT64_C(")
            value = self.number()
            self.eat("));")
            check(i < self.n and value < 2, "bad exception bit test")
            return [("bit", i, value)]
        left = self.decl("bool")
        if self.at("{"):
            self.eat("{")
            prefix = self.condition(left, post)
            self.eat("}")
        else:
            prefix = [self.compare(left, self.word, (0, 0))]
        if self.at(dst):
            check(prefix == [("match",)], "unrecognized negation")
            self.eat(dst, "=not(", left, ");")
            return [("nested",)]
        out = self.decl("bool")
        self.eat("if(", left, "){")
        if post:
            self.eat(out, "=true;}else{")
            rest = self.condition(out, True)
            self.eat("}")
        else:
            rest = self.condition(out)
            self.eat("}else{", out, "=false;}")
        if dst is None:
            dst = self.decl("bool")
            self.test = dst
        self.eat(dst, "=", out, ";")
        return prefix+rest

    def compare(self, dst, temp, field):
        self.eat(dst, "=(", temp)
        op = self.pop("==|!=")
        self.eat("UINT64_C(")
        val = self.number()
        self.eat("));")
        check(val < 1 << (64-field[0] if field[0] else self.n), "invalid comparison literal")
        return (op, *field, val)

    def skip(self, next_label):
        self.eat("if(!(", self.test, ")){goto", next_label, ";}")

    def fail(self, kind):
        exc = self.decl("struct zexception")
        self.eat("CREATE(zexception)(&", exc, ");", "zError_"+kind, "(&", exc, ",UNIT);",
                 "COPY(zexception)(current_exception,", exc, ");have_exception=true;",
                 "COPY(sail_string)(throw_location,")
        location = self.pop(r'"src/\w+\.sail:[0-9]+\.[0-9]+-[0-9]+\.[0-9]+"')[1:-1]
        self.eat(");")
        self.cleanup()
        self.eat("KILL(zexception)(&", exc, ");goto", self.exception, ";KILL(zexception)(&", exc, ");")
        return location

    def cleanup(self):
        if self.tuple:
            self.eat("KILL(", self.tuple, ")(&zmergez3var);")

    def propagate(self):
        self.eat("if(have_exception){")
        self.cleanup()
        self.eat("goto", self.exception, ";}}")

    def row(self, label):
        self.eat("{")
        pc = self.scratch()
        self.eat("COPY(sail_int)(&", pc, ",zmergez3var.ztup0);")
        self.word = self.decl("uint64_t")
        self.eat(self.word, "=zmergez3var.ztup1;")
        conditions = self.condition(None)
        self.skip(label)
        self.eat("{CONVERT_OF(sail_int,mach_int)(&zSEE,INT64_C(")
        tag = self.number()
        self.eat("));")
        result = self.decl("unit")
        self.eat(result, "=UNIT;}")
        check(0 < tag <= 3939 and conditions.pop() == ("see", tag), "bad signed guard")
        need = [a[1:] for a in conditions if a[0] == "=="]
        avoid = [a[1:] for a in conditions if a[0] == "!="]
        nested = ("nested",) in conditions
        check(need and conditions == [("==", *f) for f in need]+[("!=", *f) for f in avoid]+
              ([("nested",)] if nested else []), "unaccounted comparison")
        fields = {}
        while self.at("uint64_t"):
            name, field = self.extract(self.word)
            fields[name] = field
        invalid, location = [], ""
        if self.at("bool"):
            pred = self.decl("bool")
            self.eat("{")
            tests = self.condition(pred, True)
            self.eat("}if(", pred, "){")
            invalid = [t[1:] for t in tests if t[0] == "bit"]
            check(invalid and len(invalid) == len(tests), "unknown exception predicate")
            location = self.fail("ConstrainedUnpredictable")
            self.eat("}else{")
        checked = self.at("{")
        if checked:
            self.checked.add(tag)
            self.eat("{")
        self.eat(self.ret, "=")
        target = self.pop(r"zdecode_\w+")
        self.eat("(")
        args = []
        if fields:
            for i in range(len(fields)):
                if i:
                    self.eat(",")
                args.append(fields.pop(self.pop(r"z\w+")))
        else:
            self.eat("UNIT")
        self.eat(");")
        if checked:
            self.propagate()
        if invalid:
            self.eat("}")
        self.eat("goto", self.finish, ";}", label, ":;")
        return Row(tag, need, avoid, nested, invalid, target, args, location)

    def route(self, label):
        self.eat("{")
        self.word = self.decl("uint64_t")
        self.eat(self.word, "=zopcode;")
        tests = []
        if self.at("uint64_t"):
            temp, field = self.extract(self.word)
            self.test = self.decl("bool")
            tests = [self.compare(self.test, temp, field)]
        elif self.at("bool"):
            tests = self.condition(None)
        if tests:
            self.skip(label)
        self.eat("{", self.ret, "=")
        callee = self.pop("z__Decode"+self.group+r"_\w+")
        self.eat("(zpc,zopcode);")
        self.propagate()
        self.eat("goto", self.finish, ";}", label, ":;")
        check(all(t[0] == "==" for t in tests), "unexpected selector")
        return [t[1:] for t in tests], callee.removeprefix("z__Decode")

    def read(self):
        root = self.group in ("A64", "A32")
        self.eat("unit", "z__Decode"+self.group, "(sail_int")
        pc = self.fresh("zpc" if root else r"zgsz3\d+")
        self.eat(",uint64_t")
        word = self.fresh("zopcode" if root else r"zgsz3\d+")
        self.eat("){")
        labels = self.labels()
        self.tuple, miss, rows = None, None, []
        if root:
            rows = [self.route(label) for label in labels]
        elif labels:
            self.tuple = f"ztuple_z8z5izCz0z5bv{self.n}z9"
            self.eat("struct", self.tuple, "zmergez3var;CREATE(", self.tuple, ")(&zmergez3var);",
                     "COPY(sail_int)(&((&zmergez3var)->ztup0),", pc, ");zmergez3var.ztup1=", word, ";")
            for label in labels[:-1]:
                rows.append(self.row(label))
            self.eat("{")
            miss = self.fail("Undefined")
            self.eat("goto", self.finish, ";}", labels[-1], ":;")
        else:
            miss = self.fail("Undefined")
        if labels:
            self.eat(self.finish, ":;")
            self.cleanup()
        self.eat(self.end, ":;return", self.ret, ";", self.exception, ":;return UNIT;}")
        check(self.i == len(self.t), "extra C commands")
        return rows, miss


def read(model):
    spans = census.index(model)
    tables, routes, misses, expected, hooks, checked, regions = {}, {}, {}, Counter(), set(), set(), {}
    for name, span in spans.items():
        if not name.startswith("z__Decode") or name.startswith("z__DecodeExecute"):
            continue
        group = name.removeprefix("z__Decode")
        body = model[span]
        parser = Reader(group, body)
        rows, miss = parser.read()
        if miss is None:
            routes[group] = rows
        else:
            tables[group], misses[group] = rows, miss
            checked.update(parser.checked)
            check(all(r.target in spans for r in rows), "no generated call target")
        cells = {v.encode() for v in parser.cells}
        key = name.encode()
        region = rb.region(model, span, key, cells)
        regions[group] = region
        if cells:
            refs = rb.SLOT.findall(body)
            check(len(refs) == 5*len(rows) and cells.isdisjoint(expected), "bad scratch references")
            for i in range(0, len(refs), 5):
                a, b = refs[i], refs[i+2]
                check(refs[i:i+5] == [a,a,b,b,b], "wrong SEE lifetime")
                expected[a], expected[b] = 5, 6
            check(Counter(rb.SLOT.findall(region)) == Counter({c: expected[c] for c in cells}),
                  "wrong scratch region")
            hooks.add(key)
            expected[b"startup_"+key] = expected[b"finish_"+key] = 2
    rb.hooks(model, hooks)
    occurrences = re.finditer(rb"zghz3\d+|(?:startup|finish)_z\w+", model)
    check(Counter(m[0] for m in occurrences if m[0] in expected) == expected, "nonlocal scratch")
    return tables, misses, routes, checked, regions
