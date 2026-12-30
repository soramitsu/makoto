"""Project the reached UXTX case of DecodeRegExtend, ExtendReg and Extend.

Follow the Sail and generated C data paths to their X_read operand.
An extension code records the source register index, low subrange kept
and zero count. Cases and shifts are checked again in Lean.
"""
from itertools import product

if __package__:
    from . import memory_single as mem
else:
    import memory_single as mem

ms, z, ex, check = mem.ms, mem.z, mem.ex, mem.check
BUILTINS = "ab4473cdfcb885e3abe8013cfe9f557e62e6c22d903af16263c5b6af06c6bf8f"
TYPES = tuple("ExtendType_"+suffix for suffix in "UXTB UXTH UXTW UXTX SXTB SXTH SXTW SXTX".split())
EMPTY = object()


def helpers(sail, model, spans):
    base = ms.read_regular(sail.parent/"v8_base.sail", 6 << 20, "missing extend helper")
    check(ms.digest(base) == ms.bodies.BASE_SHA256, "changed base helpers")
    primitives = ms.read_regular(sail.parent/"builtins.sail", 1 << 20, "missing builtins")
    check(ms.digest(primitives) == BUILTINS, "changed builtins")
    return {k: ms.bodies.extract((primitives if k == "Extend" else base).decode("ascii"),
                                 model, spans, "z"+k) for k in ("DecodeRegExtend", "ExtendReg", "Extend")}


def decode_sail(text):
    reader = mem.syntax.Reader(text, False)
    for token in "function DecodeRegExtend op = { match op {".split():
        reader.take(token)
    mapping = {}
    for _ in range(8):
        pattern = reader.take()
        check(pattern.startswith("0b") and len(pattern) == 5, "unexpected UXTX bit pattern")
        for token in ("=>", "{", "return", "("):
            reader.take(token)
        mapping[int(pattern, 2)] = reader.ident()
        for token in (")", "}", ","):
            reader.take(token)
    for token in "_ => { return ( undefined : ExtendType ) } } }".split():
        reader.take(token)
    check(reader.peek() == "<end>" and len(mapping) == 8, "bad extension decoder")
    return mapping[3]


class CDecoder(ex.Execution):
    """Use the restricted C statement semantics. Capture the enum return."""
    def __init__(self, text):
        reader = mem.syntax.Reader(text, True)
        for token in "enum zExtendType zDecodeRegExtend ( uint64_t zop )".split():
            reader.take(token)
        body = mem.syntax.flatten(reader.block())
        check(reader.peek() == "<end>", "incomplete C decoder")
        self.c = True
        self.guards, self.decisions, self.events = [], (), []
        self.env = {"zop": 3}
        self.types = {}
        self.fuel = 1000
        self.code = tuple(("return", ("call", "capture", (s[1],))) if s[0] == "return" else s
                          for s in body)
        self.answer = None

    def read(self, k):
        if k.removeprefix("z") in TYPES:
            return k.removeprefix("z")
        return super().read(k)

    def primitive(self, k, args):
        if k == "capture":
            self.answer, = args
            return 0
        return super().primitive(k, args)

    def result(self):
        check(self.run(self.code) and not self.guards and not self.events, "bad decoder path")
        return self.answer


def append(a, b):
    if a is EMPTY:
        return b
    if b is EMPTY:
        return a
    return z.Concat(a, b)


class Extend(mem.Helper):
    def __init__(self, case, name, values):
        super().__init__(case, name, values)
        if name == "Extend" and not self.c:
            self.env["M"] = self.read("x").size()

    def read(self, k):
        name = k.removeprefix("z") if self.c else k
        if name in TYPES:
            return name
        return super().read(k)

    def eval(self, t):
        if t[0] == "@":
            return append(self.eval(t[1]), self.eval(t[2]))
        return super().eval(t)

    def primitive(self, k, args):
        n = k.removeprefix("z") if self.c else k
        if n == "X_read":
            i, bits = args
            check(0 <= i < 32 and bits == 64 and self.case.read_index is None, "bad offset X_read")
            self.case.read_index = i
            return self.case.value
        if n == "Extend":
            v, width, unsigned = args
            check(width == 64 and unsigned is True and v.size() <= width, "unexpected UXTX result")
            return Extend(self.case, n, args).result()
        if k in ("Min", "min_int"):
            check(len(args) == 2 and all(type(a) is int for a in args), "bad minimum")
            return min(args)
        if k == "length_lbits":
            return args[0].size()
        if n == "Zeros":
            count, = args
            check(count in (0, 3), "unexpected zero count")
            return ex.bv(0, count) if count else EMPTY
        if k == "CONVERT_OF:sbits:lbits" and args[0] is EMPTY:
            check(args[1] is True, "wrong empty bit order")
            return EMPTY
        if k == "append_ss":
            return append(*args)
        return super().primitive(k, args)


class Offset:
    def __init__(self, pairs, c):
        self.pairs, self.c = pairs, c
        self.value = z.BitVec("offset_source", 64)
        self.read_index = None

    def project(self, reg, shift):
        result = Extend(self, "ExtendReg", (reg, "ExtendType_UXTX", shift, 64)).result()
        check(self.read_index == reg and result.size() == 64, "wrong shift operand")
        check(z.is_true(z.simplify(result == (self.value << shift))), "wrong UXTX displacement")
        # Extract the unsimplified subrange and zero suffix. A C/Sail
        # extension from exactly 64 bits to 64 bits is an identity.
        zero_count = 0
        if ms.kind(result, z.Z3_OP_CONCAT):
            result, suffix = ms.binary(result, z.Z3_OP_CONCAT)
            check(z.is_bv_value(suffix) and suffix.as_long() == 0, "nonzero UXTX suffix")
            zero_count = suffix.size()
        check(ms.kind(result, z.Z3_OP_EXTRACT) and result.arg(0).eq(self.value)
              and result.params()[1] == 0, "not an X_read low slice")
        return self.read_index, result.params()[0]+1, zero_count


def generate(pairs):
    left, right = pairs["DecodeRegExtend"]
    check(decode_sail(left) == CDecoder(right).result() == "ExtendType_UXTX", "wrong extension type")
    lines = ["import MemoryCallsBound", "namespace NiuePay.MemoryCalls.UXTX",
             "abbrev Code := Nat × Nat × Nat", "def observed : Bool → Nat → Nat → Option Code"]
    for c, reg, shift in product((False, True), range(32), (0, 3)):
        code = Offset(pairs, c).project(reg, shift)
        values = ",".join(map(ms.nat, code))
        lines.append(f"  | {ms.bit(c)},{reg},{2**shift} => some ({values})")
    lines += ["  | _,_,_ => none", "end NiuePay.MemoryCalls.UXTX", ""]
    return "\n".join(lines)
