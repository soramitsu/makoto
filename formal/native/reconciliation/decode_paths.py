"""Extract guarded expressions for normal execution of decoder bodies.

Branch outcomes select paths for export. Lean reevaluates the path
conditions on each original operand list. The parser, normalization of
primitives and extraction of paths are trusted. No C input is executed.
"""
from dataclasses import dataclass
import re

if __package__:
    from . import nofold_helpers
else:
    import nofold_helpers

if __package__:
    from .decode_syntax import parse, require
else:
    from decode_syntax import parse, require

UNSET = object()
ROUNDING = object()
UNDEFINED = frozenset("zundefined_"+t for t in """
BranchType CompareOp Constraint FPConvOp FPRounding ImmediateOp LogicalOp MemOp MoveWideOp VBitOp
""".split())
ENUM = """BranchType_DIR BranchType_DIRCALL BranchType_RET BranchType_INDIR BranchType_INDCALL
LogicalOp_AND LogicalOp_ORR LogicalOp_EOR MoveWideOp_K MoveWideOp_Z MoveWideOp_N MemOp_LOAD
MemOp_STORE MemOp_PREFETCH ReduceOp_ADD VBitOp_VEOR VBitOp_VBSL VBitOp_VBIT VBitOp_VBIF
CompareOp_EQ CompareOp_GE CompareOp_GT CompareOp_LE ImmediateOp_MOVI ImmediateOp_MVNI
ImmediateOp_ORR ImmediateOp_BIC FPConvOp_MOV_FtoI FPConvOp_MOV_ItoF""".split()
ENUMS = {e: 128+i for i, e in enumerate(ENUM)}


@dataclass(frozen=True)
class Value:
    value: int
    term: tuple
    width: int = 0

    def resized(self, width):
        return Value(self.value, self.term, width)


def nat(n, width=0):
    return Value(n, ("lit", n), width)


def expr(op, *args, width=0):
    require(all(isinstance(a, Value) for a in args), "undefined operand in "+op)
    a, b, c = ([v.value for v in args]+[0, 0])[:3]
    match op:
        case "==":
            n = int(a == b)
        case "!=":
            n = int(a != b)
        case ">":
            n = int(a > b)
        case "<":
            n = int(a < b)
        case "+":
            n = a+b
        case "-":
            n = a-b
        case "*":
            n = a*b
        case "div":
            n = a//b
        case "<<":
            n = a << b
        case ">>":
            n = a >> b
        case "|":
            n = a | b
        case "&":
            n = a & b
        case "not":
            n = int(not a)
        case "high":
            n = a.bit_length()-1
        case "b64":
            n = (a | ((2**64 - 2**b) if a >> (b-1) else 0))
        case "bit":
            n = (a & ~(1 << b)) | (c << b)
        case _: raise ValueError("unsupported operator "+op)
    require(0 <= n < 2**256, "expression out of range")
    return Value(n, (op, *(v.term for v in args)), width)


def mask(w):
    return expr("-", expr("<<", nat(1), w), nat(1))


class Run:
    def __init__(self, raw, c, fields, args):
        name, params, self.body = parse(raw, c)
        self.c = c
        self.env = {k: Value(x, ("arg", i), sz) for i, (k, (_, sz), x) in
                    enumerate(zip(params, fields, args, strict=True))}
        self.types = {}
        self.conditions = []
        self.output = None
        self.helpers = []
        self.name = name

    def test(self, v):
        require(isinstance(v, Value) and v.value in (0, 1), "undefined or non-Boolean test")
        self.conditions.append((v.term, v.value))
        return bool(v.value)

    def need(self, v):
        require(self.test(v), "unsatisfied decoder precondition")

    def bounded(self, value, limit):
        self.need(expr("<", value, nat(limit)))
        return value

    def read(self, k):
        if k in self.env:
            require(self.env[k] is not UNSET, "unset C operand "+k)
            return self.env[k]
        if k == "undefined" and not self.c:
            return None
        if k in ("true", "false"):
            return nat(int(k == "true"))
        if self.c and k in ("UNIT", "have_exception", "UINT64_MAX"):
            return nat((1 << 64)-1 if k == "UINT64_MAX" else 0)
        name = k.removeprefix("z") if self.c else k
        require(name in ENUMS, "unknown variable "+k)
        return nat(ENUMS[name])

    def evaluate(self, node):
        op, *rest = node
        if op == "lit":
            t, = rest
            require(len(t) == 1 or t[0] != "0" or t[:2] in ("0x", "0b"), "octal literal")
            return nat(int(t, 0), len(t)-2 if t.startswith("0b") else 0)
        if op == "var":
            return self.read(rest[0])
        if op == "if":
            return self.evaluate(rest[1 if self.test(self.evaluate(rest[0])) else 2])
        if op == "call":
            return self.call(*rest)
        if op == "in":
            a = self.evaluate(rest[0])
            require(rest[1][0] == "set", "invalid constraint")
            result = nat(0)
            for choice in rest[1][1]:
                result = expr("|", result, expr("==", a, self.evaluate(choice)))
            return result
        if op == "string":
            return rest[0]
        a = self.evaluate(rest[0])
        if op == "not":
            return expr("not", a)
        if not self.c and op in ("|", "&"):
            take_right = self.test(a) == (op == "&")
            return self.evaluate(rest[1]) if take_right else a
        b = self.evaluate(rest[1])
        if op == "slice":
            return self.slice(a, b, self.evaluate(rest[2]))
        if op == "@":
            require(a.width and b.width, "invalid bit append")
            return expr("|", expr("<<", a, nat(b.width)), b, width=a.width+b.width)
        if self.c and op in ("<<", ">>"):
            self.bounded(b, 64)
        return expr(op, a, b)

    def slice(self, v, hi, lo):
        self.bounded(hi, v.width)
        self.need(expr("<", lo, expr("+", hi, nat(1))))
        length = expr("+", expr("-", hi, lo), nat(1))
        return expr("&", expr(">>", v, lo), mask(length), width=length.value)

    def replicate(self, v, n):
        self.bounded(n, 17)
        self.need(expr("==", n, nat(n.value)))
        require(v.width > 0, "missing element width")
        return expr("*", v, nat(sum(1 << (i*v.width) for i in range(n.value))), width=v.width*n.value)

    def masks(self, n, imms, immr, flag, w):
        # Reached UBFM and unreplicated logical bitmasks.
        self.need(expr("==", w, expr("<<", nat(32), n)))
        self.need(expr("==", flag, expr("not", n)))
        self.bounded(immr, w.value)
        self.bounded(imms, w.value-flag.value)
        ones = mask(expr("+", imms, nat(1)))
        rot = expr("|", expr(">>", ones, immr), expr("<<", ones, expr("-", w, immr)))
        diff = expr("&", expr("-", expr("+", w, imms), immr), expr("-", w, nat(1)))
        return expr("&", rot, mask(w), width=w.value), mask(expr("+", diff, nat(1))).resized(w.value)

    def semantic(self, k, args):
        self.helpers.append(k)
        if k == "DecodeBitMasks":
            return self.masks(*args)
        if k == "AdvSIMDExpandImm":
            op, cmode, imm = args
            self.need(expr("==", cmode, nat(14)))
            if self.test(op):
                self.need(expr("==", imm, nat(0)))
                return nat(0, 64)
            return self.replicate(imm.resized(8), nat(8))
        # Private codes for LSL and UXTX, independent of C enum ordinals.
        if k in ("DecodeShift", "DecodeRegExtend"):
            a, = args
            self.need(expr("==", a, nat(0 if k == "DecodeShift" else 3)))
            return a
        if k == "HighestSetBit":
            a, = args
            self.need(expr(">", a, nat(0)))
            return expr("high", a)
        if k == "SignExtend":
            a, sz = args
            self.need(expr("==", sz, nat(64)))
            require(0 < a.width <= 64, "missing sign width")
            return expr("b64", a, nat(a.width), width=64)
        if k == "ZeroExtend":
            a, sz = args
            self.need(expr("<", nat(a.width-1), sz))
            self.bounded(sz, 129)
            return a.resized(sz.value)
        if k == "Replicate":
            return self.replicate(*args)
        if k == "LSL":
            a, shift = args
            self.bounded(shift, 64)
            return expr("&", expr("<<", a, shift), nat(2**64-1), width=64)
        if k in ("UInt", "constraint"):
            x, = args
            return x
        if k == "Zeros":
            x, = args
            self.bounded(x, 129)
            self.need(expr("==", x, nat(x.value)))
            return nat(0, x.value)
        if k == "DIV":
            a, b = args
            self.need(expr(">", b, nat(0)))
            return expr("div", a, b)
        if k == "not_bool":
            return expr("not", *args)
        raise ValueError("unmodeled primitive "+k)

    def execute(self, name, args):
        require(self.output is None, "more than one execute call")
        if name == "execute_aarch64_instrs_float_convert_int":
            # Reached FMOV uses neither rounding nor signedness. The C
            # compiler initializes the undefined Boolean to false.
            require(len(args) == 8 and args[6] is (ROUNDING if self.c else None), "unexpected FMOV inputs")
            self.need(expr("==", args[4], nat(ENUMS["FPConvOp_MOV_FtoI"])))
            if self.c:
                self.need(expr("==", args[7], nat(0)))
            else:
                require(args[7] is None, "unexpected Sail signedness")
            args = args[:6]
        require(all(isinstance(a, Value) for a in args), "undefined execute argument")
        self.output = (name, args)
        return nat(0)

    def clear_tuple(self, name):
        for field in (".ztup0", ".ztup1"):
            self.env.pop(name+field, None)

    def call(self, k, nodes):
        if not self.c:
            args = [self.evaluate(x) for x in nodes]
            if k.startswith("execute_"):
                return self.execute(k, args)
            if k == "assert":
                v, = args
                self.need(v)
                return nat(0)
            return self.semantic(k, args)
        if nodes and nodes[0][0] == "ref":
            dst = nodes[0][1]
            if k.startswith(("CREATE:", "RECREATE:")):
                require(len(nodes) == 1 and re.fullmatch(r"zg[ahs]z[0-9]+", dst),
                        "unexpected allocation "+dst)
                self.clear_tuple(dst)
                self.env[dst] = UNSET
                return nat(0)
            require(dst in self.env, "unknown destination "+dst)
            if k.startswith("KILL:"):
                require(len(nodes) == 1, "invalid kill")
                self.clear_tuple(dst)
                del self.env[dst]
                return nat(0)
            args = [self.evaluate(x) for x in nodes[1:]]
            result = self.write_call(k, args)
            if isinstance(result, tuple):
                self.env[dst+".ztup0"], self.env[dst+".ztup1"] = result
            else:
                self.env[dst] = result
            return nat(0)
        args = [self.evaluate(x) for x in nodes]
        if k.startswith("zexecute_"):
            return self.execute(k[1:].replace("zz", "z"), args)
        if k in ("UINT64_C", "INT64_C"):
            x, = args
            require(nodes[0][0] == "lit", "nonliteral C macro")
            return x
        if k == "zHaveFP16Ext" and nofold_helpers.enabled():
            require(nodes == (("var", "UNIT"),), "wrong FP16 arguments")
            return nat(1)
        if k in UNDEFINED:
            require(nodes == (("var", "UNIT"),), "unexpected undefined arguments")
            return ROUNDING if k == "zundefined_FPRounding" else None
        if k in ("zAdvSIMDExpandImm", "zDecodeShift", "zDecodeRegExtend"):
            return self.semantic(k[1:], args)
        if k == "CONVERT_OF:mach_int:sail_int":
            x, = args
            return self.bounded(x, 2**63)
        if k in ("CONVERT_OF:fbits:lbits", "CONVERT_OF:sbits:lbits"):
            x, flag = args
            self.need(flag)
            return x
        if k == "sail_assert":
            x, _ = args
            self.need(x)
            return nat(0)
        if k == "update_fbits":
            return expr("bit", *args)
        ops = {"not": "not", "shl_mach_int": "<<", "safe_rshift": ">>", "eq_int": "==",
               "zneq_int": "!=", "eq_zBranchType": "==", "eq_zMemOp": "==", "zneq_anyzIEMemOpz5zK": "!="}
        require(k in ops, "unsupported C function "+k)
        return expr(ops[k], *args)

    def write_call(self, k, args):
        if k == "zZeros" and nofold_helpers.enabled():
            # Keep the constant 12-bit zero in the same form as the optimized build.
            require(args == [nat(12)], "expected literal zero width 12")
            return nat(0, 12)
        if k == "UNDEFINED:lbits":
            return None
        if k in ("CONVERT_OF:sail_int:mach_int", "COPY:sail_int", "sail_unsigned", "z__id"):
            x, = args
            return x
        if k == "CONVERT_OF:lbits:fbits":
            x, w, flag = args
            self.need(flag)
            self.need(expr("==", w, nat(w.value)))
            return self.bounded(x, 1 << w.value).resized(w.value)
        if k == "CONVERT_OF:lbits:sbits":
            x, flag = args
            self.need(flag)
            return x
        if k == "vector_subrange_lbits":
            return self.slice(*args)
        if k in ("add_int", "sub_int", "mult_int", "shl_int", "z_shl_int_general"):
            return expr({"add_int": "+", "sub_int": "-", "mult_int": "*"}.get(k, "<<"), *args)
        ops = {"sign_extend": "SignExtend", "zero_extend": "ZeroExtend", "shiftl": "LSL",
               "zfdiv_int": "DIV", "ediv_int": "DIV", "zDecodeBitMasks": "DecodeBitMasks",
               "zHighestSetBit": "HighestSetBit", "replicate_bits": "Replicate"}
        require(k in ops, "unsupported C primitive "+k)
        return self.semantic(ops[k], args)

    def pattern(self, v, pat):
        if pat == "_":
            return True
        if isinstance(pat, tuple):
            require(len(pat) == v.width, "wrong pattern width")
            m = x = 0
            for bit in pat:
                require(bit in ("bitzero", "bitone", "_"), "unknown pattern bit")
                m = 2*m + int(bit != "_")
                x = 2*x + int(bit == "bitone")
            test = expr("==", expr("&", v, nat(m)), nat(x))
        else:
            want = nat(int(pat, 0)) if pat[0].isdigit() else self.read(pat)
            test = expr("==", v, want)
        return self.test(test)

    def run(self, body):
        i = 0
        while i < len(body):
            op, *s = body[i]
            i += 1
            if op == "declare":
                self.clear_tuple(s[0])
                self.types[s[0]] = s[1]
                self.env[s[0]] = UNSET
            elif op == "assign":
                dst, node, _ = s
                if self.c:
                    require(dst.split(".")[0] in self.env, "nonlocal assignment "+dst)
                value = self.evaluate(node)
                if self.types.get(dst) == "bool":
                    require(isinstance(value, Value) and value.value in (0, 1),
                            "non-Boolean write to "+dst)
                if self.types.get(dst) in ("fbits", "uint64_t", "int64_t"):
                    bits = 63 if self.types[dst] == "int64_t" else 64
                    require(isinstance(value, Value) and 0 <= value.value < 2**bits,
                            "narrowing write to "+dst)
                self.env[dst] = value
            elif op == "tuple":
                names, node, scope = s
                for name, val in zip(names, self.evaluate(node), strict=True):
                    if name != "_":
                        self.env[name] = val
                self.run(scope)
            elif op == "match":
                x = self.evaluate(s[0])
                for pat, arm in s[1]:
                    if self.pattern(x, pat):
                        self.run(arm)
                        break
                else:
                    raise ValueError("unmatched Sail value")
            elif op == "if":
                self.run(s[1 if self.test(self.evaluate(s[0])) else 2])
            elif op == "test":
                if not self.test(self.evaluate(s[0])):
                    i = s[1]
            elif op == "jump":
                require(s[0] >= i, "backward jump in decoder")
                i = s[0]
            elif op == "eval":
                self.evaluate(s[0])
            elif op == "return":
                self.need(expr("==", self.evaluate(s[0]), nat(0)))
                return True
            else:
                raise ValueError("unknown statement "+op)
        return False

    def finish(self):
        require(self.run(self.body) == self.c, "missing normal return")
        require(self.output, "no execute call")
        name, args = self.output
        return name, tuple(a.value for a in args)


def compare(sail, c, fields, args):
    a, b = (Run(text, mode, fields, args) for mode, text in enumerate((sail, c)))
    require(b.name == "z"+a.name.replace("z", "zz"), "wrong C decoder symbol")
    x, y = a.finish(), b.finish()
    require(x == y, f"unequal execution requests {x} {y}")
    return a, b
