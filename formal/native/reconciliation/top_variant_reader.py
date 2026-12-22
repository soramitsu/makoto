"""Strict statement reader for the live-width ARM Sail 0.19 C emission.

The four helper bodies are read whole. The two ExceptionClass local blocks
start at the declaration of il and end at the result tuple construction.
The rest of ExceptionClass determines the input flags and exception class.
"""
import re

from decode_syntax import flatten, require
from top_lower import ABI, Lower, NULL, UNSET, lit
from top_reader import ControlReader, parse

INTEGER = "sail_int"
WIDTH = ("width",)
DIV_ARGS = (WIDTH, lit(8))
SIGNATURES = {
    "z__id": ("sail_int*", INTEGER),
    "zfdiv_int": ("sail_int*", INTEGER, INTEGER),
    "zThisInstrLength": ("sail_int*", "unit"),
    "zNextInstrAddr": ("lbits*", INTEGER),
}
IL = ("zAArch32_ExceptionClass", "zAArch64_ExceptionClass")


def choose(c, y, n):
    if y == n:
        return y
    if c in (lit(0), lit(1)):
        return y if c == lit(1) else n
    return "choose", c, y, n


def merge(c, y, n):
    require(len(y) == len(n), "path-dependent number of assertions")
    return tuple(choose(c, a, b) for a, b in zip(y, n))


def primitive(op, args):
    """Check each use and retain signed arithmetic and both branch results."""
    types = tuple(t for t, _ in args)
    xs = tuple(x for _, x in args)
    if op in ("UINT64_C", "INT64_C"):
        require(types == ("literal",) and 0 <= xs[0][1] < 2**63, "constant macro")
        return ("uint64_t" if op == "UINT64_C" else "int64_t"), xs[0]
    if op in ("lt", "gt", "lteq", "eq_int"):
        require(types == (INTEGER, INTEGER), "integer comparison")
        return "bool", ({"eq_int": "eq"}.get(op, op), *xs)
    if op == "eq_z__InstrEnc":
        require(types == ("encoding", "encoding"), "encoding comparison")
        return "bool", ("eq", *xs)
    if op == "==":
        require(types == ("uint64_t", "uint64_t"), "bit comparison")
        return "bool", ("eq", *xs)
    if op == "not":
        require(types == ("bool",), "negated flag")
        return "bool", ("eq", xs[0], lit(0))
    if op in ("sub_int", "tdiv_int", "add_int"):
        require(types == (INTEGER, INTEGER), "integer operation")
        return INTEGER, ({"sub_int": "minus", "add_int": "plus", "tdiv_int": "trunc"}[op], *xs)
    if op in ("COPY:sail_int", "z__id"):
        require(types == (INTEGER,), "integer copy")
        return args[0]
    if op == "zThisInstrLength":
        require(args == (("unit", NULL),), "instruction length argument")
        return INTEGER, WIDTH
    if op == "zfdiv_int":
        require(types == (INTEGER, INTEGER), "floor division")
        return INTEGER, ("floor", *xs)
    if op == "CONVERT_OF:sail_int:mach_int":
        require(types == ("int64_t",), "machine integer conversion")
        return INTEGER, xs[0]
    if op == "CONVERT_OF:mach_int:sail_int":
        require(types == (INTEGER,), "narrowing")
        return "int64_t", ("machine", xs[0])
    if op == "CONVERT_OF:lbits:fbits":
        require(types == ("uint64_t", "uint64_t", "bool")
                and xs[1:] == (lit(64), lit(1)), "64-bit input")
        return "lbits", ("bits", xs[0])
    if op == "add_bits_int":
        require(types == ("lbits", INTEGER) and xs[0][0] == "bits", "PC addition")
        return "lbits", ("bits", ("add64", xs[0][1], xs[1]))
    if op == "CONVERT_OF:fbits:lbits":
        require(types == ("lbits", "bool") and xs[0][0] == "bits" and xs[1] == lit(1),
                "64-bit output")
        return "uint64_t", xs[0][1]
    if op == "vector_subrange_lbits":
        require(types == ("lbits", INTEGER, INTEGER) and xs[0][0] == "bits", "slicing")
        return "lbits", ("slice", xs[0][1], xs[1], xs[2])
    if op in ("CONVERT_OF:sbits:lbits", "CONVERT_OF:lbits:sbits"):
        _, target, source = op.split(":")
        require(types == (source, "bool") and xs[0][0] == "slice" and xs[1] == lit(1),
                "slice representation")
        return target, xs[0]
    raise ValueError("unmodeled helper expression " + op)


CONSTANTS = {
    "z_PC": ("uint64_t", ("pc",)),
    "z__ThisInstrEnc": ("encoding", ("enc",)),
    "z__T16": ("encoding", lit(2)),
    "z__T32": ("encoding", lit(3)),
    "true": ("bool", lit(1)),
    "false": ("bool", lit(0)),
    "UNIT": ("unit", NULL),
}


def read(env, x):
    if x[0] == "var":
        pair = env.get(x[1], CONSTANTS.get(x[1]))
        require(pair and pair[1] != UNSET, "unavailable variable " + x[1])
        return pair
    if x[0] == "lit":
        return "literal", lit(int(x[1], 0))
    if x[0] == "call":
        require(x[1] in ("UINT64_C", "INT64_C", "CONVERT_OF:mach_int:sail_int",
                         "CONVERT_OF:fbits:lbits", "CONVERT_OF:sbits:lbits",
                         "lt", "gt", "lteq", "eq_int", "eq_z__InstrEnc", "not"), "pure function")
        return primitive(x[1], tuple(read(env, t) for t in x[2]))
    if x[0] == "==":
        return primitive(x[0], tuple(read(env, t) for t in x[1:]))
    raise ValueError("illegal read " + str(x))


def execute(text, name):
    """Evaluate every path, retaining conditions, assertions and result."""
    local = name in IL
    if local:
        # Keep the unmodified local declarations, control, and assertions.
        start = text.index("uint64_t zil;")
        require(text.count("uint64_t zil;") == 1, "ambiguous il binding")
        tail = text[start:]
        stop = tail.index("struct ztuple_")
        verify_pair(name, text, tail[stop:])
        rd = ControlReader("{" + tail[:stop] + "}", True)
        env = {"zil_is_valid": ("bool", ("valid",))}
        if name == IL[1]:
            env["zfrom_32"] = ("bool", ("from32",))
        out = "zil"
    else:
        rd = ControlReader(text, True)
        result, symbol, params = rd.c_head()
        require(result == "void" and symbol == name
                and tuple(t for t, _ in params) == SIGNATURES[name], "width helper ABI")
        out = params[0][1]
        require(re.fullmatch(r"zcbz3\d+", out) and text.count(out) >= 2, "output parameter")
        require(text.count(out) == text.count("(*(&"+out+"))") + 1, "output pointer access")
        # The first parameter is already a pointer. Resolve only its exact
        # (*(&p)) indirection, keeping its target separate from scratch.
        rd = ControlReader(text.replace("(*(&"+out+"))", "&"+out), True)
        rd.c_head()
        env = {out: (params[0][0][:-1], UNSET)}
        for (kind, key), term in zip(params[1:], (("x",), ("y",))):
            require(key not in env and key not in CONSTANTS, "helper argument alias")
            env[key] = (kind, term)
    code = flatten(rd.block())
    require(rd.peek() == "<end>", "trailing code " + name)
    return evaluate(code, env, out)


def evaluate(code, env, out):
    touched = set()
    scratch = {}
    frozen = set(env) - {out}

    def run(i, env, guards):
        while i < len(code):
            touched.add(i)
            op = code[i]
            i += 1
            if op[0] == "jump":
                require(i <= op[1] <= len(code), "backwards jump")
                i = op[1]
                continue
            if op[0] == "test":
                kind, cond = read(env, op[1])
                require(kind == "bool" and i <= op[2] <= len(code), "helper guard")
                return merge(cond, run(i, env.copy(), guards), run(op[2], env, guards))
            if op[0] == "declare":
                key = op[1]
                require(key not in env and key not in CONSTANTS
                        and (key == "zil" or re.fullmatch(r"zg[as]z3\d+", key)), "helper local")
                env[key] = (op[2], UNSET)
                continue
            if op[0] == "assign":
                key, rhs = op[1:3]
                if rhs[:2] == ("call", "sail_assert"):
                    cond, msg = rhs[2]
                    kind, predicate = read(env, cond)
                    require(kind == "bool" and msg[0] == "string", "sail_assert")
                    guards += (predicate,)
                    val = ("unit", NULL)
                else:
                    val = read(env, rhs)
            elif op[0] == "eval":
                expr = op[1]
                require(expr[0] == "call" and expr[2] and expr[2][0][0] == "ref",
                        "expected output reference")
                fn, args = expr[1:]
                key = args[0][1]
                if fn.startswith("RECREATE:"):
                    ty = fn.split(":")[1]
                    require(ty in (INTEGER, "lbits") and len(args) == 1
                            and re.fullmatch(r"zghz3\d+", key), "helper scratch")
                    require(scratch.setdefault(key, ty) == ty, "scratch type")
                    env[key] = (ty, UNSET)
                    continue
                require(fn in ("COPY:sail_int", "z__id", "sub_int", "add_int", "tdiv_int",
                               "zThisInstrLength", "zfdiv_int", "CONVERT_OF:sail_int:mach_int",
                               "CONVERT_OF:lbits:fbits", "CONVERT_OF:lbits:sbits",
                               "add_bits_int", "vector_subrange_lbits"), "helper call " + fn)
                require(key == out or key in scratch, "helper output")
                val = primitive(fn, tuple(read(env, t) for t in args[1:]))
            else:
                raise ValueError("unexpected helper control " + str(op))
            require(key in env and key not in frozen and env[key][0] == val[0], "assignment type " + key)
            env[key] = val
        require(env[out][1] != UNSET, "unwritten output")
        return (env[out][1], *guards)

    values = run(0, env, ())
    return values, {"instructions": len(code), "visited": len(touched), "scratch": scratch}


def verify_pair(name, text, tail):
    """Require il in component 1 of the actual output on the matched path."""
    ty = r"ztuple_z8z5izCz0z5bv1z9"
    head = re.match(r"void " + name + r"\(struct " + ty + r" \*(zcbz3\d+),", text)
    require(head, "exception result type")
    suffix = re.sub(r"\s+", "", tail)
    pattern = (r"struct" + ty + r"(zgsz3\d+);CREATE\(" + ty + r"\)\(&\1\);"
               r"COPY\(sail_int\)\(&\(\(&\1\)->ztup0\),zghz3\d+\);"
               r"\1\.ztup1=zil;COPY\(" + ty + r"\)\(\(\*\(&" + head[1] + r"\)\),\1\);"
               r"goto(cleanup_\d+);")
    m = re.match(pattern, suffix)
    require(m and suffix.count(m[2] + ":;") == 1, "exception il result")
    final = suffix[suffix.index(m[2]+":;") + len(m[2])+2:]
    cleanup = re.match(r"(?:KILL\(" + ty + r"\)\(&zgsz3\d+\);)+goto(end_function_\d+);", final)
    require(cleanup and re.search(cleanup[1] + r":;goto(end_function_\d+);"
                                  r"end_block_exception_\d+:;goto\1;\1:;}$", final),
            "normal exception result return")


def getter(text, name, register):
    """Follow the actual return edges of one nonthrowing word getter."""
    rd = ControlReader(text, True)
    result, actual, params = rd.c_head()
    require(result == "uint64_t" and actual == name and len(params) == 1 and
            params[0][0] == "unit", "getter ABI")
    code = flatten(rd.block())
    require(rd.peek() == "<end>", "getter tail")
    values = {register: True}
    position = 0
    while position < len(code):
        op = code[position]
        position += 1
        if op[0] == "jump":
            require(position <= op[1] < len(code), "getter jump")
            position = op[1]
        elif op[0] == "declare":
            require(op[1] not in values and op[2] == "uint64_t", "getter declaration")
            values[op[1]] = False
        elif op[0] == "assign":
            require(op[1] in values and op[1] != register and op[2][0] == "var"
                    and values.get(op[2][1]), "getter operand")
            values[op[1]] = True
        else:
            require(op[0] == "return" and op[1][0] == "var" and values.get(op[1][1]),
                    "getter result")
            return
    raise ValueError("getter fallthrough")


class PatchedLower(Lower):
    """Add two live helper calls to the frozen wrapper interpreter."""

    def __init__(self, fun):
        super().__init__(fun)
        self.step = set()

    def primitive(self, s, name, args):
        if name == "zPC_read":
            require(self.c and self.fn == "__FetchInstr" and args == (NULL,), "PC getter use")
            return "reg", "pc"
        return super().primitive(s, name, args)

    def bind(self, s, x, cont, thrown):
        if x[:2] in (("call", "zThisInstrLength"), ("call", "zfdiv_int")):
            require(self.c and self.fn == "__InstructionExecute", "width call position")
            ref, *args = (self.pure(s, a) for a in x[2])
            key = ref[1]
            require(ref[0] == "ref" and s.types.get(key) == INTEGER and s.env[key] == UNSET,
                    "integer output scratch")
            if x[1] == "zThisInstrLength":
                require(args == [NULL], "width call arguments")
                value = ("liveWidth", ("reg", "enc"))
            else:
                numerator, denominator = args
                require(numerator == ("liveWidth", ("reg", "enc")) and denominator[0] == "lit",
                        "width division operands")
                value = ("liveStep", numerator, denominator)
            # Preserve the mutable read through all temporaries. Lower.State
            # rejects a read across any intervening call or mutation.
            s.store(key, value)
            return cont(s, NULL)
        return super().bind(s, x, cont, thrown)

    def runtime(self, s, x, k):
        if x[1] == "add_bits_int":
            ref, bits, n = (self.pure(s, a) for a in x[2])
            if n[0] == "liveStep":
                key = ref[1]
                require(bits == ("bits", 64, ("reg", "pc")) and ref[0] == "ref"
                        and s.types.get(key) == "lbits" and s.env[key] == UNSET, "live PC addition")
                s.store(key, ("bits", 64, ("advanceC", n, ("reg", "pc"))))
                return self.exec(s, k)
        return super().runtime(s, x, k)

    def assign(self, s, key, v, k):
        if key == "z_PC":
            require(self.c and self.fn == "__InstructionExecute" and v[0] == "advanceC"
                    and v[1][0] == "liveStep" and v[2] == ("reg", "pc"), "live PC assignment")
            denominator = v[1][2][1]
            self.step.add(denominator)
            s.epoch += 1
            return "advance", ("runtime", denominator), self.exec(s, k)
        return super().assign(s, key, v, k)


def lower(name, text):
    body = parse(name, text, True, ABI[name])
    interpreter = PatchedLower(body)
    tree = interpreter.run()
    expect = {8} if name == "__InstructionExecute" else set()
    require(interpreter.step == expect, "instruction step denominator")
    return tree, {"instructions": len(body.instructions), "visited": len(interpreter.visited),
                  "parameters": body.parameters, "divisors": sorted(interpreter.step)}


def helpers(c):
    values, statistics = {}, {}
    for name in (*SIGNATURES, *IL):
        values[name], statistics[name] = execute(c[name], name)
    require(values["z__id"] == (("x",),), "identity helper")
    length, = values["zThisInstrLength"]
    division, = values["zfdiv_int"]
    following, guard = values["zNextInstrAddr"]
    il32, = values[IL[0]]
    il64, legal = values[IL[1]]
    require(length == ("choose", ("eq", ("enc",), lit(2)), lit(16), lit(32)),
            "live width selection")
    require(following == ("slice", ("add64", ("pc",), ("floor", *DIV_ARGS)),
                          ("machine", ("minus", ("x",), lit(1))), lit(0)),
            "next PC slice")
    require(il32 == il64 == ("choose", ("valid",),
                             ("choose", ("eq", WIDTH, lit(32)), lit(1), lit(0)), lit(1)),
            "dynamic exception length")
    return {"width": length, "division": division, "slice": following, "bounds": guard,
            "il32": il32, "il64": il64, "legal": legal}, statistics
