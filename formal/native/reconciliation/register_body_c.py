"""Typed symbolic projection of the five generated C register routines.

Only pure scalar scratch work is merged across conditional arms.
Branches producing a value or write are retained in the output tree.
"""
from copy import deepcopy
import re

if __package__:
    from .register_body_sources import (PROCS, VEC, check, checked, exact, flat, idx,
                                        match, op, prototype)
else:
    from register_body_sources import (PROCS, VEC, check, checked, exact, flat, idx,
                                       match, op, prototype)


def routine(src, name):
    head = prototype(name)
    check(src.startswith(head), "wrong C prototype")
    before, body = src[len(head):].split(f"void startup_z{name}(void)\n{{")
    startup, body = body.split("\n}", 1)
    body, finish = body.split(f"void finish_z{name}(void)\n{{")
    cells = [match(r"(lbits|sail_int) (zghz\d+);", s) for s in before.strip().splitlines()]
    check(len(set(n for t, n in cells)) == len(cells), "duplicate declaration")
    exact(startup, " ".join(f"CREATE({t})(&{n});" for t, n in cells))
    exact(finish, " ".join(f"KILL({t})(&{n});" for t, n in reversed(cells)) + " }")
    ret, params = PROCS[name]
    header, code = body.strip().split("\n{", 1)
    out, = set(re.findall(r"\bzcbz\d+\b", body))
    exact(header, f"{ret} z{name}({params.replace('OUT', out)})")
    declared = [x for group in re.findall(r"__label__ ([^;]+);", code) for x in group.split(", ")]
    defined = re.findall(r"\b(\w+_\d+): ;", code)
    check(len(set(defined)) == len(defined) and sorted(defined) == sorted(declared), "label binding")

    code = re.sub(r"__label__ [^;]+; ", "", flat(code))
    if ret == "void":
        tail = r"goto (end_function_\d+); end_block_exception_\d+: ; goto \3; \3: ; \}"
    else:
        dead = "UNIT" if ret == "unit" else "undefined_sbits()"
        tail = rf"return {out}; end_block_exception_\d+: ; return {re.escape(dead)}; \}}"
    code, end, *_ = match(r"(.*) (end_function_\d+): ; " + tail, code)
    # A folded return must run directly to the epilogue. Retain a stop marker
    # so that neither a following statement nor a missing return can be hidden.
    clean = (r"goto (cleanup_\d+); /\* unreachable after return \*/ goto (end_cleanup_\d+); "
             rf"\1: ; goto {end}; \2: ;")
    code, count = re.subn(clean, "STOP;", code)
    expected = 0 if name == "V_set" else 2 if name in ("X_read", "Vpart_read") else 1
    check(count == expected, "changed cleanup paths")
    if name == "V_set":
        code, count = re.subn(r'goto (finish_match_\d+); \} case_\d+: ; '
                              r'sail_match_failure\("V_set"\); \1: ;', "}", code)
        check(count == 2, "changed V_set match")
        code = code.replace("/* Case with num_cases: 1 */ ", "")
    return cells, out, code + " }"


def blocks(code):
    stream = iter(re.findall(r"if \(\w+\)|else|[{}]|[^ ;{}][^;{}]*;", code))
    # The lexical projection must consume all text.
    tokens = [s.strip() for s in stream]
    exact(" ".join(tokens), code)
    seq = iter(tokens)

    def block():
        result = []
        for s in seq:
            if s == "}":
                return result
            if s == "{":
                result.append(("block", block()))
            elif s.startswith("if "):
                key, = match(r"if \((\w+)\)", s)
                check(next(seq) == "{", "missing then")
                left = block()
                check(next(seq) == "else" and next(seq) == "{", "missing else")
                result.append(("if", key, left, block()))
            else:
                result.append(("stmt", s))
        raise ValueError("unclosed scope")

    tree = block()
    check(next(seq, None) is None, "text following C function")
    return tree


class State:
    def __init__(self, name, cells, out):
        self.name, self.out = name, out
        self.kinds = {"zn": "sail_int", "zwidth": "int64_t"}
        self.values = {"zn": ".n", "zwidth": ".width"}
        if name == "Vpart_read":
            self.kinds.update(zpart="sail_int", zwidth="sail_int")
            self.values["zpart"] = ".part"
        if name.endswith("set"):
            self.kinds["zvalue_name"] = "sbits" if name == "X_set" else "lbits"
            self.values["zvalue_name"] = ".value"
        self.inputs = set(self.kinds)
        if PROCS[name][0] == "void":
            self.kinds[out] = "lbits"
        self.static = {k: t for t, k in cells}
        self.opened = set()
        self.guards = []
        self.effect = None
        self.stopped = False
        self.vl_calls = []

    def read(self, k, t):
        if t == "int64_t" and (m := re.fullmatch(r"INT64_C\((\d+)\)", k)):
            return idx(m[1])
        if t == "unit" and k == "UNIT":
            return "unit"
        if t == "bool" and k in ("true", "false"):
            return k
        check(self.kinds.get(k) == t and k in self.values, f"bad {t} read of {k}")
        return self.values[k]

    def write(self, k, t, v):
        check(self.kinds.get(k) == t and k not in self.inputs and k not in self.values,
              f"bad or repeated {t} write to {k}")
        self.values[k] = v

    def issue(self, e):
        check(self.effect is None, "multiple writes")
        self.effect = e

    def statement(self, s):
        if s == "STOP;":
            self.stopped = True
            return
        if m := re.fullmatch(r"(sbits|unit|uint64_t|int64_t|bool) (z\w+);", s):
            t, k = m.groups()
            check(k not in self.kinds and k not in self.static and
                  re.fullmatch(r"z(?:gsz|gaz|cbz)\d+|zVL|zvlen", k), "bad local " + k)
            self.kinds[k] = t
            return
        if m := re.fullmatch(r"RECREATE\((lbits|sail_int)\)\(&(zghz\d+)\);", s):
            t, k = m.groups()
            check(self.static.get(k) == t and k not in self.opened, "bad scratch reset " + k)
            self.kinds[k] = t
            self.opened.add(k)
            return
        if m := re.fullmatch(rf"vector_update_{VEC}\(&z_Z, z_Z, (\w+), (\w+)\);", s):
            self.issue(op("setZ", self.read(m[1], "sail_int"), self.read(m[2], "lbits")))
            return
        if m := re.fullmatch(r"(\w+) = (.*);", s):
            dst, rhs = m.groups()
            if rhs == "zCurrentVL_read(UNIT)":
                self.vl_calls.append("vl")
                self.write(dst, "int64_t", ".vl")
            elif rhs == "zPSTATE.zEL":
                self.write(dst, "uint64_t", "el")
            elif v := re.fullmatch(r"zIsSVEEnabled\((\w+)\)", rhs):
                check(self.read(v[1], "uint64_t") == "el", "wrong current EL")
                self.vl_calls.append("sve")
                self.write(dst, "bool", "sve")
            elif v := re.fullmatch(r'sail_assert\((\w+), "src/v8_base.sail:[0-9.-]+"\)', rhs):
                self.guards.append(self.read(v[1], "bool"))
                self.write(dst, "unit", "unit")
            elif v := re.fullmatch(r"\((\w+) == (INT64_C\(\d+\))\)", rhs):
                self.write(dst, "bool", op("eq", *(self.read(a, "int64_t") for a in v.groups())))
            elif v := re.fullmatch(r"(gteq|lteq|zneq_int|eq_int|lt)\((\w+), (\w+)\)", rhs):
                a, b = [self.read(k, "sail_int") for k in (v[2], v[3])]
                tag = {"gteq": "le", "lteq": "le", "zneq_int": "ne", "eq_int": "eq", "lt": "lt"}[v[1]]
                self.write(dst, "bool", op(tag, b, a) if v[1] == "gteq" else op(tag, a, b))
            elif v := re.fullmatch(r"CONVERT_OF\(mach_int, sail_int\)\((\w+)\)", rhs):
                self.write(dst, "int64_t", self.read(v[1], "sail_int"))
            elif v := re.fullmatch(r"CONVERT_OF\((sbits|fbits), lbits\)\((\w+), true\)", rhs):
                t, fn = ("sbits", "small") if v[1] == "sbits" else ("uint64_t", "fixed")
                self.write(dst, t, op(fn, self.read(v[2], "lbits")))
            elif v := re.fullmatch(r"zget_R\((\w+)\)", rhs):
                self.write(dst, "uint64_t", op("getR", self.read(v[1], "int64_t")))
            elif v := re.fullmatch(r"zset_R\((\w+), (\w+)\)", rhs):
                self.issue(op("setR", self.read(v[1], "int64_t"), self.read(v[2], "uint64_t")))
                self.write(dst, "unit", "unit")
            else:
                check(dst in self.kinds, "unknown destination " + dst)
                self.write(dst, self.kinds[dst], self.read(rhs, self.kinds[dst]))
            return
        # Non-scalar primitives receive an explicit destination.
        fn, ptr, args = match(r"(.+?)\((\(\*\(&\w+\)\)|&\w+), (.*)\);", s)
        if ptr == "(*(&" + self.out + "))":
            check(PROCS[self.name][0] == "void", "unexpected output pointer")
            dst = self.out
        else:
            dst, = match(r"&(zghz\d+)", ptr)
        if fn == "CONVERT_OF(lbits, fbits)":
            a, = match(r"(\w+), UINT64_C\(64\) , true", args)
            self.write(dst, "lbits", op("unpack64", self.read(a, "uint64_t")))
        elif fn == "CONVERT_OF(lbits, sbits)":
            a, = match(r"(\w+), true", args)
            self.write(dst, "lbits", self.read(a, "sbits"))
        elif fn == "vector_access_"+VEC:
            k, = match(r"z_Z, (\w+)", args)
            self.write(dst, "lbits", op("getZ", self.read(k, "sail_int")))
        else:
            signature = {
                "CONVERT_OF(sail_int, mach_int)": ("sail_int", "", "int64_t"),
                "z__id": ("sail_int", "", "sail_int"),
                "COPY(lbits)": ("lbits", "", "lbits"),
                "sub_int": ("sail_int", "sub", "sail_int sail_int"),
                "mult_int": ("sail_int", "mul", "sail_int sail_int"),
                "zZeros": ("lbits", "zeros", "sail_int"),
                "zero_extend": ("lbits", "extend", "lbits sail_int"),
                "zV_read": ("lbits", "getV", "sail_int int64_t"),
                "vector_subrange_lbits": ("lbits", "slice", "lbits sail_int sail_int"),
                "vector_update_subrange_lbits": ("lbits", "updateLow", "lbits sail_int sail_int lbits"),
            }
            check(fn in signature, "unknown operation " + fn)
            t, tag, params = signature[fn]
            vals = [self.read(k, tp) for k, tp in zip(args.split(", "), params.split(), strict=True)]
            self.write(dst, t, op(tag, *vals) if tag else vals[0])

    def branch(self, key, yes, no):
        cond = self.read(key, "bool")
        left, right = deepcopy(self), deepcopy(self)
        left.guards = []
        right.guards = []
        left.run(yes)
        right.run(no)
        check(self.vl_calls == left.vl_calls == right.vl_calls, "conditional system access")
        self.opened |= left.opened | right.opened
        if left.stopped or right.stopped:
            check(left.stopped and right.stopped and self.out not in self.values, "early return")
            for p in (left, right):
                check(p.effect is None, "read with side effects")
            value = op("branch", cond, *(checked(p.guards, op("result", p.read(
                self.out, self.kinds[self.out]))) for p in (left, right)))
            self.issue(value)
            self.stopped = True
            return
        check(not left.guards and not right.guards, "nested assertions")
        if left.effect or right.effect:
            self.issue(op("branch", cond, left.effect or ".skip", right.effect or ".skip"))
        # A scalar join can initialize one outer local, and cannot change
        # any of the unconditional scratch values.
        changed = [k for k in self.kinds if k not in self.values and
                   (k in left.values or k in right.values)]
        check(len(changed) == 1, "unexpected scalar join")
        k, = changed
        t = self.kinds[k]
        a, b = left.read(k, t), right.read(k, t)
        if t == "bool" and a == "true":
            joined = op("either", cond, b)
        elif t == "bool" and b == "false":
            joined = op("both", cond, a)
        elif t == "int64_t" and cond == "sve":
            joined = op("sve", a, b)
        else:
            check(t == "unit" and a == b == "unit", "unknown scalar conditional")
            joined = "unit"
        self.write(k, t, joined)

    def run(self, tree, *, outer=False):
        live = set(self.kinds)
        for item in tree:
            check(not self.stopped, "statement follows return")
            if item[0] == "block":
                self.run(item[1])
            elif item[0] == "if":
                self.branch(*item[1:])
            else:
                self.statement(item[1])
        if not outer:
            for k in set(self.kinds) - live - set(self.static):
                del self.kinds[k]
                self.values.pop(k, None)


def c_body(name, src):
    cells, out, code = routine(src, name)
    state = State(name, cells, out)
    state.run(blocks(code), outer=True)
    check(state.opened == set(state.static), "missing scratch reset")
    check(state.stopped == (name != "V_set"), "wrong return")
    check(state.vl_calls == (["vl", "sve"] if name == "V_set" else []), "unexpected SVE calls")
    if name.endswith("set"):
        state.read(out, "unit")
        value = state.effect
    elif name == "V_read":
        check(state.effect is None, "unexpected vector write")
        value = op("result", state.read(out, "lbits"))
    else:
        check(state.kinds[out] == ("sbits" if name == "X_read" else "lbits"), "bad result type")
        value = state.effect
    check(value, "missing action")
    return checked(state.guards, value), sorted(state.static)
