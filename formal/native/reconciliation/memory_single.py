"""Follow normal little-endian Mem_* calls down to AArch64_MemSingle_*__1.

Run the actual wrappers and both __2 bodies using the existing restricted
statement interpreter, with symbolic high address bits, data and replies.
Retain low-to-high offsets, sizes, alignment flags and pair flags.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
import re
from types import SimpleNamespace

if __package__:
    from . import decode_syntax as syntax, memory_sources as ms
else:
    import decode_syntax as syntax
    import memory_sources as ms

ex = ms.execution
check = ms.check
z = ms.z
SINGLE = "AArch64_MemSingle_"
ROUTINES = tuple("Mem_"+op+suffix for op in ("read", "set") for suffix in ("", "__1", "__2")) + (
    SINGLE+"read", SINGLE+"set")
ENUM = {"Constraint_NONE": 410, "Constraint_FAULT": 411, "Unpredictable_DEVPAGE2": 412,
        "AccessType_ASIMD": 413, "AccessType_GPR": 414, "AccessType_GCS": 415}
FAULT = "AArch64_UnalignedAccessFaults"
GET_A = "_get_SCTLR_EL1_Type_A"
DESCRIPTORS = ("NewAccDesc", "CreateAccDescASIMD", "CreateAccDescGPR")
PROFILE = (*DESCRIPTORS, "AlignmentEnforced", "TranslationRegime", FAULT)
FLAGS = ("rcw", "ls64", "exclusive", "atomicop", "acqsc", "acqpc", "relsc")
BOOLS = (False, True)


def helpers(sail, model, spans):
    base = ms.read_regular(sail.parent/"v8_base.sail", 6 << 20, "missing base helpers")
    check(ms.digest(base) == ms.bodies.BASE_SHA256, "changed base helpers")
    text = base.decode("ascii")
    check_profile(profile_sources(text, model, spans))
    return {name: ms.bodies.extract(text, model, spans, "z"+name) for name in ROUTINES}


class HelperReader(syntax.Reader):
    def expr(self, minimum=0):
        # The generated C copies its result into the retained lbits *.
        if self.c and self.peek() == "(" and self.peek(1) == "*":
            for x in ("(", "*", "(", "&", self.dest, ")", ")"):
                self.take(x)
            return ("ref", self.dest)
        return super().expr(minimum)

    def s_stmt(self):
        if self.name in DESCRIPTORS and self.peek() == "accdesc" and self.peek(1) == ".":
            lhs = self.expr()
            self.take("=")
            return ("assign", lhs[1], self.expr(), False)
        if self.name == "TranslationRegime" and self.tokens[self.pos:self.pos+4] == ["return", "(", "undefined", ":"]:
            for t in ("return", "(", "undefined", ":", "Regime", ")"):
                self.take(t)
            return ("eval", ("call", "Unreachable", ()))
        if self.peek() == "(" and self.peek(1) == "highhalf":
            for x in ("(", "highhalf", "@", "lowhalf", ")", "=", "value_name"):
                self.take(x)
            split = ("call", "halves", (("var", "value_name"),))
            return ("tuple", ("highhalf", "lowhalf"), split, ())
        return super().s_stmt()

    def c_stmt(self):
        if (self.name in DESCRIPTORS and self.peek() == "struct" and
                self.peek(1) in ("zMPAMinfo", "zAccessDescriptor") and self.peek(3) == "="):
            # The generator returns a dummy structure on its exception exit.
            # Its initializer is opaque and reaching it must fail.
            for _ in range(4):
                self.take()
            self.take("{")
            while not self.eat("}"):
                check(self.take() not in ("{", ";"), "unexpected dummy initializer")
            self.take(";")
            return (("eval", ("call", "zUnreachable", ())),)
        return super().c_stmt()

    def helper(self, name):
        self.name = name
        self.execution = True
        self.dest = None
        write = "_set" in name
        predicate = name in ("IsAligned__1", "AllInAlignedQuantity", "AlignmentEnforced", FAULT)
        direct = predicate or name in (*DESCRIPTORS, "TranslationRegime", GET_A)
        prelude = name in ("Align_bits", "Align_int", "Slice_int", "Zeros")
        ret = "bool" if predicate else "unit" if write else "void"
        if self.c and name in DESCRIPTORS:
            self.take("struct")
            self.take("zAccessDescriptor")
        elif self.c and name == "TranslationRegime":
            self.take("enum")
            self.take("zRegime")
        else:
            self.take(("uint64_t" if name == GET_A else ret) if self.c else "function")
        self.take("z"+name if self.c else name)
        bare = not self.c and name in ("NewAccDesc", "TranslationRegime")
        if not bare:
            self.take("(")
        if self.c and not write and not direct:
            self.take("sail_int" if name in ("Align_int", "fdiv_int") else "lbits")
            self.take("*")
            self.dest = self.ident()
            self.take(",")
        if self.c:
            def formal():
                ty = self.take()
                if ty == "enum" and name in ("ExtendReg", *DESCRIPTORS):
                    self.take("zExtendType" if name == "ExtendReg" else
                              "zAccessType" if name == "NewAccDesc" else "zMemOp")
                elif ty == "struct":
                    self.take("zSCTLR_EL1_Type" if name == GET_A else "zAccessDescriptor")
                else:
                    check(ty in ("uint64_t", "int64_t", "sail_int", "lbits", "bool") or
                          (ty == "unit" and name == "AlignmentEnforced"), "bad formal")
                return self.ident()
            args = self.args(formal)
        else:
            args = (self.ident(),) if bare else self.args(self.ident)
            self.take("=")
        if prelude and not self.c:
            body = (("eval", ("call", "return", (self.expr(),))),)
        else:
            body = self.block()
        if direct and self.c:
            body = tuple(("return", ("call", "capture", (s[1],))) if s[0] == "return" else s
                         for s in body)
        check(self.peek() == "<end>" and len(set(args)) == len(args) and self.dest not in args,
              "bad memory helper definition")
        return args, self.dest, syntax.flatten(body) if self.c else body


@lru_cache(maxsize=64)
def parse(text, c, name):
    if name != "DecodeRegExtend":
        return HelperReader(text, c).helper(name)
    reader = syntax.Reader(text, c)
    if not c:
        return reader.tokens
    for token in "enum zExtendType zDecodeRegExtend ( uint64_t zop )".split():
        reader.take(token)
    body = syntax.flatten(reader.block())
    check(reader.peek() == "<end>", "incomplete C decoder")
    return ("zop",), None, body


class Helper(ex.Execution):
    def __init__(self, case, name, values):
        self.name = name
        self.case = case
        self.c = case.c
        text = case.pairs[name][self.c]
        args, self.dest, self.code = parse(text, self.c, name)
        self.env = dict(zip(args, values, strict=True))
        self.types = {}
        self.decisions = ()
        self.guards = []
        self.events = []
        self.fuel = 20000
        self.undefined = 0
        self.returned = None
        if self.dest:
            self.env[self.dest] = None
        if not self.c and name.endswith("_set__2"):
            # Sail's unconstrained bool is shadowed before use.
            check("let joinedpair : bool = false" in text, "missing joinedpair binding")

    def result(self):
        returned = self.run(self.code)
        check(not self.events and not self.guards, "unmodelled helper")
        if self.dest:
            check(not returned, "unexpected void return")
            return self.read(self.dest)
        if self.c:
            check(returned, "missing C return")
            return self.returned if self.returned is not None else 0
        return self.returned if self.returned is not None else 0

    def read(self, k):
        if not self.c:
            k = k.removeprefix("'")
        name = k.removeprefix("z") if self.c else k
        if name in ENUM:
            return ENUM[name]
        if self.name in ROUTINES and k.endswith(".zacctype" if self.c else ".acctype"):
            check(self.read(k.split(".")[0]) is self.case.descriptor, "wrong descriptor origin")
            return self.case.access_type
        return super().read(k)

    def assign(self, k, value):
        check(self.name not in ROUTINES or "." not in k, "unexpected memory field write")
        super().assign(k, value)

    def eval(self, t):
        # The low endpoint expression in the generated pair-store branch
        # evaluates the signed int64_t addition (-1)+1.
        if (self.c and t[0] == "+" and t[1][0] == "var" and
                t[2] == ("call", "INT64_C", (("lit", "1"),)) and
                self.types.get(t[1][1]) == "int64_t"):
            check(self.read(t[1][1]) == -1,
                  "unexpected signed interval endpoint")
            return 0
        return super().eval(t)

    def primitive(self, k, args):
        n = k.removeprefix("z") if self.c else k
        x = self.case
        if (k == "return" and not self.c) or (k == "capture" and self.c):
            check(self.returned is None and len(args) <= 1, "unexpected Sail return")
            self.returned = args[0] if args else 0
            return 0
        if k == "halves" and not self.c:
            v, = args
            w = self.read("halfsize")*8
            check(w > 0 and v.size() == w*2, "invalid tuple split")
            return ex.sub(v, 2*w-1, w), ex.sub(v, w-1, 0)
        if k == "zundefined_Constraint":
            return None
        if k in ("eq_zConstraint", "eq_zAccessType"):
            return args[0] == args[1]
        if n in ROUTINES:
            check(n in ("Mem_read__2", "Mem_set__2", SINGLE+"read", SINGLE+"set"),
                  "unexpected helper recursion")
            return Helper(x, n, args).result()
        if n in (SINGLE+"read__1", SINGLE+"set__1"):
            return x.single(n, args)
        if n == "BigEndian":
            check(args == [x.access_type], "unexpected endian argument")
            return False
        if n == FAULT:
            desc, address, width = args
            check(desc is x.descriptor and z.is_bv(address) and address.eq(x.address) and width == x.width,
                  "unexpected fault argument")
            check(x.unaligned and not x.queried and not x.parts, "unexpected fault predicate")
            x.queried = True
            return x.enforced
        if k == "RECREATE:zFaultRecord" and self.c:
            check(not args, "unexpected fault allocation")
            return None
        if n == "AlignmentFault":
            check(x.enforced and x.queried and not x.parts and x.record is None and
                  len(args) == 1 and args[0] is x.descriptor,
                  "wrong alignment fault descriptor or order")
            x.record = object()
            return x.record
        if n == "AArch64_Abort":
            address, record = args
            check(x.record is not None and record is x.record and z.is_bv(address) and
                  address.eq(x.address) and not x.parts, "wrong alignment abort")
            raise AlignmentAbort
        if n == "HaveLSE2Ext":
            check(not args, "unexpected LSE2 argument")
            return x.lse
        if n == "HaveLRCPC3Ext":
            check(not args, "unexpected LRCPC3 argument")
            return x.rcpc
        if n == "ConstrainUnpredictable":
            check(args == [ENUM["Unpredictable_DEVPAGE2"]], "unexpected constraint")
            return ENUM["Constraint_NONE" if x.dev else "Constraint_FAULT"]
        if n == "IsAligned__1":
            a, b = args
            check(a.eq(x.address) and b in (1, 8, 16), "unexpected alignment")
            return x.residue % b == 0
        if n == "AllInAlignedQuantity":
            a, b, c = args
            check(a.eq(x.address) and b == x.width and c == 16, "unexpected aligned quantity")
            return x.residue + b <= c
        return super().primitive(k, args)


def profile_sources(text, model, spans):
    sources = {name: ms.bodies.extract(text, model, spans, "z"+name) for name in PROFILE}
    fields = re.findall(r"^bitfield SCTLR_EL1_Type : bits\(64\) =\s*\{([^{}]+)\}", text, re.M)
    check(len(fields) == 1 and re.findall(r"^\s*A : (.*)$", fields[0], re.M) == ["1..1,"] and
          re.findall(r"^register SCTLR_EL1 : (.*)$", text, re.M) == ["SCTLR_EL1_Type"],
          "changed Sail SCTLR_EL1.A field")
    a, b = spans[("z"+GET_A).encode()]
    sources[GET_A] = (None, model[a:b].decode("ascii"))
    return sources


class Profile(Helper):
    """Interpret the descriptor and alignment path on the retail EL0 profile."""

    def read(self, k):
        key = k.replace(".z", ".").removeprefix("z") if self.c else k
        if key in ("PSTATE.EL", "EL0", "EL1", "EL2", "EL3"):
            return 0 if key == "PSTATE.EL" else int(key[-1])
        if key in ("Regime_EL10", "Regime_EL20", "Regime_EL30", "Regime_EL2", "Regime_EL3", "SS_Secure"):
            return key
        if key == "SCTLR_EL1":
            return {"bits": self.case.sctlr}
        if "." in k:
            record, field = k.split(".")
            data = self.read(record)
            field = field.removeprefix("z") if self.c else field
            check(isinstance(data, dict) and field in data, "uninitialized profile field "+k)
            if self.name == FAULT:
                self.case.path.append(field)
            return data[field]
        return super().read(k)

    def assign(self, k, value):
        if "." in k:
            record, field = k.split(".")
            data = self.read(record)
            check(isinstance(data, dict), "unexpected profile field write")
            data[field.removeprefix("z") if self.c else field] = value
        else:
            if not self.c and k == "accdesc" and value is None:
                value = {}
            super().assign(k, value)

    def eval(self, t):
        if not self.c and t == ("slice", ("var", "SCTLR_EL1"), ("var", "A"), ("var", "A")):
            self.case.path.append(GET_A)
            return ex.sub(self.case.sctlr, 1, 1)
        return super().eval(t)

    def primitive(self, k, args):
        n = k.removeprefix("z") if self.c else k
        if n in ("AlignmentEnforced", "TranslationRegime", GET_A, "NewAccDesc"):
            if n != "NewAccDesc":
                self.case.path.append(n)
            if n == "AlignmentEnforced":
                check(not args, "unexpected alignment control arguments")
                args = [0] if self.c else []
            return ex.simple(Profile(self.case, n, args).result())
        if k == "zundefined_AccessDescriptor":
            return {}
        if k in ("eq_zMemOp", "eq_zSecurityState"):
            return args[0] == args[1]
        if n in ("ELIsInHost", "ELUsingAArch32"):
            check(args == [int(n == "ELUsingAArch32")], "wrong profile EL")
            self.case.path.append(n)
            return False
        if n in ("CurrentSecurityState", "SecurityStateAtEL"):
            check(args == ([] if n == "CurrentSecurityState" else [0]), "wrong security-state EL")
            return "SS_NonSecure"
        if n == "GenMPAMcurEL":
            return object()
        if n in ("InStreamingMode", "HaveTME"):
            check(not args, "unexpected feature argument")
            return False
        return super().primitive(k, args)


def check_profile(pairs):
    if __package__:
        from .regenerated_run import CONTROLS
    else:
        from regenerated_run import CONTROLS
    check(CONTROLS["EL"] == CONTROLS["nRW"] == CONTROLS["SM"] == 0 and
          CONTROLS["HCR_EL2"] == 1 << 31 and CONTROLS["SCR_EL3"] == 0x501 and
          CONTROLS["SCTLR_EL1"] == 0x30d00805 and CONTROLS["SCTLR_EL1"] & 2 == 0,
          "unexpected retail alignment profile")
    # Check the C field accessor independently on an arbitrary control word.
    x = SimpleNamespace(pairs=pairs, c=True, path=[])
    word = z.BitVec("sctlr", 64)
    value = Profile(x, GET_A, [{"bits": word}]).result()
    ex.equal(value, ex.bv(ex.sub(word, 1, 1), 64), "SCTLR_EL1.A")

    for c, simd, store, hint, tag, enforce in product(BOOLS, repeat=6):
        x = SimpleNamespace(pairs=pairs, c=c, path=[])
        x.sctlr = ex.bv(CONTROLS["SCTLR_EL1"] | (int(enforce) << 1), 64)
        kind = "ASIMD" if simd else "GPR"
        op = ex.ENUM["MemOp_STORE" if store else "MemOp_LOAD"]
        args = [op, hint, tag] if simd else [op, hint, False, tag]
        desc = Profile(x, "CreateAccDesc"+kind, args).result()
        check(desc["acctype"] == ENUM["AccessType_"+kind] and desc["el"] == 0 and
              desc["read"] is (not store) and desc["write"] is store and desc["pan"] is True and
              desc["tagchecked"] is tag and desc["nontemporal"] is hint and
              all(desc[f] is False for f in FLAGS), "unexpected ordinary access descriptor")
        x.path.clear()
        value = Profile(x, FAULT, [desc, z.BitVec("address", 64), z.Int("size")]).result()
        expected = ["AlignmentEnforced", "TranslationRegime", "ELIsInHost", "ELUsingAArch32", GET_A]
        if not enforce:
            expected.extend(["acctype", *FLAGS])
        check(value is enforce and x.path == expected, "wrong ordinary alignment fault profile")


class AlignmentAbort(Exception):
    """The observed abort boundary. Exception delivery lies outside this reader."""


class Case:
    def __init__(self, pairs, c, store, width, simd, joint, residue, lse, dev, rcpc, *, enforced=False):
        self.pairs, self.c = pairs, c
        self.width, self.store, self.joint = width, store, joint
        self.residue, self.lse, self.dev, self.rcpc = residue, lse, dev, rcpc
        self.address = z.Concat(z.BitVec("page", 60), ex.bv(residue, 4))
        self.word = z.BitVec("word", width*8)
        # A token tracks the original record across by-value argument copies.
        # Reading its class alone must never reconstruct the whole record.
        self.descriptor = object()
        self.access_type = ENUM["AccessType_ASIMD" if simd else "AccessType_GPR"]
        self.unaligned = residue % (width//2 if joint else width) != 0
        self.enforced = enforced
        self.queried = False
        self.record = None
        self.offset = 0
        self.parts = []
        self.replies = []

    def single(self, name, args):
        check(self.queried == self.unaligned and not (self.unaligned and self.enforced),
              "missing fault check or abort before single")
        a, w, desc, aligned, pair, *values = args
        check(name == SINGLE+("set" if self.store else "read")+"__1", "wrong direction")
        check(w in (1, 8, 16) and self.offset + w <= self.width, "bad single size")
        check(type(aligned) is bool and type(pair) is bool and desc is self.descriptor,
              "wrong single metadata")
        check(z.is_true(z.simplify(a == self.address+self.offset)), "wrong single address")
        self.parts.append((self.offset, w, aligned, pair))
        self.offset += w
        if self.store:
            v, = values
            part = ex.sub(self.word, self.offset*8-1, (self.offset-w)*8)
            check(z.is_true(z.simplify(v == part)), "wrong single store bits")
            return 0
        check(not values, "unexpected read arguments")
        reply = z.BitVec(f"singleReply{len(self.replies)}", w*8)
        self.replies.append(reply)
        return reply

    def program(self):
        name = "Mem_"+("set" if self.store else "read")+("__1" if self.joint else "")
        args = [self.address, self.width, self.descriptor]
        if self.joint:
            args.append(True)
        if self.store:
            args.append(self.word)
        try:
            value = Helper(self, name, args).result()
        except AlignmentAbort:
            check(self.enforced and self.unaligned and not self.parts, "unexpected alignment abort")
            return None
        check(not (self.enforced and self.unaligned), "missing alignment abort")
        check(self.offset == self.width, "incomplete single calls")
        if self.store:
            check(value == 0, "bad store return")
        else:
            joined = self.replies[0] if len(self.replies) == 1 else z.Concat(*reversed(self.replies))
            check(z.is_true(z.simplify(value == joined)), "wrong load assembly")
        return tuple(self.parts)


KINDS = (("byte", 1, False), ("word", 8, False), ("vector", 16, False), ("paired", 16, True))


def observe(pairs):
    """Keep both sides. Collapse only dimensions checked to yield identical rows."""
    rows = {}
    classes = Counter()
    total = 0
    for c, (kind, width, joint), lse, dev, r in product(BOOLS, KINDS, BOOLS, BOOLS, range(16)):
        key = (c, kind, lse, dev, r)
        descriptors = BOOLS if width == 8 else [kind == "vector"]
        for store, simd, rcpc in product(BOOLS, descriptors, BOOLS):
            args = (pairs, c, store, width, simd, joint, r, lse, dev, rcpc)
            part = Case(*args).program()
            forced = Case(*args, enforced=True)
            check(forced.program() == (None if forced.unaligned else part), "different enforced path")
            check(rows.setdefault(key, part) == part, "shape varies with direction, ASIMD or LRCPC3")
            total += 1
        if c:
            check(rows[(False, *key[1:])] == rows[key], "Sail and C disagree on inner calls")
            classes[str(len(rows[key]))] += 1
    return rows, dict(classes), total


def generate(pairs):
    rows, classes, total = observe(pairs)
    lines = ["import MemoryCallsParts", "namespace NiuePay.MemoryCalls.Parts.Observed",
             "set_option maxRecDepth 16384"]
    patterns = {}
    for row in rows.values():
        if row in patterns:
            continue
        name = f"parts{len(patterns)}"
        patterns[row] = name
        definition = ms.array(ms.record(ms.nat(o), ms.nat(w), ms.bit(a), ms.bit(p))
                              for o, w, a, p in row)
        lines.append(f"private def {name} : List Part := "+definition)
    for c, name in enumerate(("sail", "generated")):
        lines.append(f"def {name} : Kind → Bool → Bool → List (List Part)")
        for (kind, _, _), lse, dev in product(KINDS, BOOLS, BOOLS):
            index = f".{kind},{ms.bit(lse)},{ms.bit(dev)}"
            row = ms.array(patterns[rows[bool(c), kind, lse, dev, r]] for r in range(16))
            lines.append(f"  | {index} => "+row)
    lines += ["end NiuePay.MemoryCalls.Parts.Observed", ""]
    return "\n".join(lines), classes, total
