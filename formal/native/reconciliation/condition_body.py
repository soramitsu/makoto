"""Extract the two pinned ConditionHolds programs into a small Lean machine."""
from pathlib import Path
import re

if __package__:
    from . import decode_syntax as syntax
    from .path_evidence import read_regular, digest, check
else:
    import decode_syntax as syntax
    from path_evidence import read_regular, digest, check

HERE = Path(__file__).resolve().parent
SAIL_HEAD = "function ConditionHolds cond = {"
C_HEAD = "bool zConditionHolds(uint64_t zcond)\n{"


# The Lean machine represents local values by naturals. It does not perform
# C's implicit conversions, so check the complete storage types before
# erasing declarations. In particular, the match selector needs three bits.
C_LOCALS = {
    name: kind
    for kind, names in {
        "uint64_t": """zgaz33220 zb__0 zgaz33221 zb__1 zgaz33222 zb__2 zgaz33223 zb__3
                       zgaz33224 zb__4 zgaz33225 zgaz33226 zb__5 zgaz33228 zgaz33229
                       zb__6 zgaz33230 zgaz33231 zgaz33232 zgaz33235""",
        "unit": "zgsz32840 zgsz32854 zgsz32853",
        "bool": """zcbz31254 zgsz32841 zgsz32842 zgsz32843 zgsz32844 zgsz32846 zgaz33227
                   zgsz32845 zgsz32847 zgsz32849 zgaz33233 zgsz32848 zgaz33237 zgaz33236
                   zgsz32852""",
        "fbits": "zgaz33234",
    }.items() for name in names.split()
}


def inputs(sail, snapshot):
    if __package__:
        from . import sail_correspondence as sc
    else:
        import sail_correspondence as sc
    data = read_regular(sail.with_name("v8_base.sail"), 2 << 20, "bad Sail base")
    check(digest(data) == sc.BASE, "changed Sail base")
    result = []
    for raw, prefix in ((data, SAIL_HEAD), (sc.hidden_dispatch.model(snapshot), C_HEAD)):
        matches = re.findall(b"^"+re.escape(prefix.encode())+rb".*?^}", raw, re.S | re.M)
        check(len(matches) == 1, "missing or duplicated ConditionHolds")
        result.append(matches[0].decode("ascii"))
    return result


def sail_steps(raw):
    check(raw.startswith(SAIL_HEAD), "changed Sail signature")
    _, _, body = syntax.parse("function ConditionHolds (cond) = {"+raw[len(SAIL_HEAD):], False)
    start, select, branch, finish = body
    check(start == ("assign", "result", ("var", "undefined"), False), "changed initial state")
    check(select[0] == "match" and branch[0] == "if" and not branch[3], "unexpected control flow")
    check(finish[0] == "eval" and finish[1][:2] == ("call", "return"), "missing return")
    result, = finish[1][2]
    cases = select[2]
    check(len(cases) == 8, "missing match arm")
    steps = []
    for pattern, arm in cases:
        check(re.fullmatch("0b[01]{3}", pattern), "unexpected case")
        assign, = arm
        steps.extend([("test", ("==", select[1], ("lit", pattern)), len(steps)+3),
                      assign, ("jump", 3*len(cases)+1)])
    invert, = branch[2]
    steps += [("reject",), ("test", branch[1], len(steps)+3), invert, ("stop", result)]
    return steps


def c_steps(raw):
    check(raw.startswith(C_HEAD), "changed C signature")
    _, _, steps = syntax.parse("unit zConditionHolds(uint64_t zcond)\n{"+raw[len(C_HEAD):], True)
    return steps


class Program:
    def __init__(self, c):
        self.c = c
        self.locals = {} if c else {"result": "bool"}

    def index(self, name):
        check(name in self.locals, "missing declaration for "+name)
        return list(self.locals).index(name)

    def expression(self, node):
        op, *xs = node
        if op == "lit":
            n = int(xs[0], 0)
            check(0 <= n < 2**64, "bad integer")
            return f"(.num {n})"
        if op == "var":
            name, = xs
            if name == ("zcond" if self.c else "cond"):
                return ".cond"
            values = {"true": 1, "false": 0}
            if self.c:
                values.update(UNIT=0, UINT64_MAX=2**64-1)
            if name in values:
                return f"(.num {values[name]})"
            for i, flag in enumerate("VCZN"):
                if name == ("zPSTATE.z" if self.c else "PSTATE.")+flag:
                    return f"(.flag {i})"
            return f"(.localAt {self.index(name)})"
        if op == "slice":
            x, hi, lo = xs
            check(hi[0] == lo[0] == "lit", "dynamic bit selection")
            return f"(.select {self.expression(x)} {int(hi[1])} {int(lo[1])})"
        if op == "call":
            name, xs = xs
            if name in ("UINT64_C", "INT64_C"):
                value, = xs
                check(self.c and value[0] == "lit", "unexpected literal")
                return self.expression(value)
            op = name
        names = {"==": "eq", "!=": "ne", "&": "mask" if self.c else "both",
                 "not": "neg", "not_bool": "neg", ">>": "shr", "safe_rshift": "shr",
                 "update_fbits": "update", "-": "sub"}
        check(op in names, "unexpected condition primitive "+op)
        return "(."+names[op]+" "+" ".join(map(self.expression, xs))+")"

    def code(self, steps):
        result = []
        for i, (kind, *xs) in enumerate(steps):
            if kind == "declare":
                name, ty = xs
                check(self.c and name not in self.locals and C_LOCALS.get(name) == ty,
                      "unexpected condition declaration "+name)
                self.locals[name] = ty
                # One fallthrough step retains all original branch addresses.
                out = f".jump {i+1}"
            elif kind == "assign":
                dst, value, _ = xs
                out = f".put {self.index(dst)} "+self.expression(value)
            elif kind in ("test", "jump"):
                check(i < xs[-1] < len(steps), "non-forward condition edge")
                out = f".jump {xs[0]}" if kind == "jump" else f".test {self.expression(xs[0])} {xs[1]}"
            elif kind in ("stop", "return"):
                out = ".stop "+self.expression(xs[0])
            elif kind == "reject" or (kind == "eval" and xs[0][:2] == ("call", "sail_match_failure")):
                out = ".reject"
            else:
                raise ValueError("unexpected step "+kind)
            result.append(out)
        if self.c:
            check(self.locals == C_LOCALS, "incomplete condition declarations")
        return "[\n  "+",\n  ".join(result)+"]"


def render(source, generated):
    out = ["import ConditionCode", "namespace NiuePay.Condition", "set_option maxRecDepth 16384"]
    for name, code in (("sail", Program(False).code(sail_steps(source))),
                       ("generated", Program(True).code(c_steps(generated)))):
        out.append(f"def {name} : List Step := {code}")
    return "\n".join(out+["end NiuePay.Condition", ""])


def declaration_controls(generated):
    steps = c_steps(generated)
    for i, step in enumerate(steps):
        if step[0] != "declare":
            continue
        _, name, kind = step
        edit = ("declare", name, "uint64_t" if kind == "bool" else "bool")
        try:
            Program(True).code(steps[:i] + (edit,) + steps[i+1:])
        except ValueError as error:
            check(str(error) == "unexpected condition declaration "+name, "wrong rejection")
        else:
            raise ValueError("accepted changed condition declaration "+name)
    print(f"Rejected {len(C_LOCALS)} changed ConditionHolds local types.")


def observed(source, generated):
    """Keep deliberate edits separate from the two unmodified programs."""
    module = render(source, generated).removesuffix("end NiuePay.Condition\n")
    out, tests = [module], []
    for j, (c, old, new, f, d) in enumerate([
        (False, "cond != 0b1111", "cond == 0b1111", 0, 15),
        (False, "PSTATE.N == PSTATE.V", "PSTATE.N != PSTATE.V", 0, 10),
        (True, "zPSTATE.zZ", "zPSTATE.zC", 4, 0),
        (True, "64 - 3", "64 - 2", 4, 8),
        (True, "not(zcbz31254)", "zcbz31254", 0, 1),
        (True, "goto case_5340;", "goto case_5341;", 0, 2),
    ]):
        text = generated if c else source
        check(old in text, "ineffective change")
        steps = (c_steps if c else sail_steps)(text.replace(old, new, 1))
        out.append(f"private def edit{j} : List Step := "+Program(c).code(steps))
        tests.append(f"execute edit{j} {f} {d} ≠ some (model {f} {d})")
    out.extend(["set_option maxHeartbeats 10000000", "theorem mutations :",
                "    "+" ∧\n    ".join(tests)+" := by decide +kernel",
                "#print axioms mutations", "end NiuePay.Condition", ""])
    return "\n".join(out)
