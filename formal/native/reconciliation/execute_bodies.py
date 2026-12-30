"""Compare normal ordered helper traces of the reached Sail and C executions.

The two restricted readers do not run input code. Helper replies are
unconstrained and shared by position. Undefined values are independent.
Assume normal returns, primitive arithmetic, isolated scratch cells,
disabled SPE and GCS. Check both LSE2 and endianness choices.
"""
from collections import Counter
from enum import Enum
import re
import z3 as z

if __package__:
    from .decode_bodies import ENUMS, nofold_active
    from .decode_syntax import parse, require
else:
    from decode_bodies import ENUMS, nofold_active
    from decode_syntax import parse, require

EXTRA = "FPConvOp_CVT_FtoI_JS FPConvOp_CVT_FtoI FPConvOp_CVT_ItoF CompareOp_LT".split()
ENUM = ENUMS | {e: 256+i for i, e in enumerate(EXTRA)}
STATE = {"SPESampleInFlight": False, "have_exception": False, "UNIT": 0,
         "true": True, "false": False, "UINT64_MAX": 2**64 - 1,
         "PC": z.BitVec("pc", 64), "PSTATE.C": z.BitVec("c", 1),
         "PSTATE.EL": z.BitVec("el", 2), "EL0": z.BitVecVal(0, 2)}
SINKS = set("""X_set SP_set V_set Mem_set Mem_set__1 BranchTo BranchNotTaken
CheckFPAdvSIMDEnabled64 CheckFPEnabled64 CheckSPAlignment AArch64_SetLSInstructionSyndrome""".split())


def bv(x, w):
    require(type(w) is int and 1 <= w <= 256, "invalid width")
    if type(x) is int:
        return z.BitVecVal(x, w)
    if z.is_int(x):
        return z.Int2BV(x, w)
    require(z.is_bv(x), "expected bit string")
    if x.size() > w:
        return z.Extract(w-1, 0, x)
    return z.ZeroExt(w-x.size(), x) if x.size() < w else x


def sub(x, hi, lo):
    require(0 <= lo <= hi < 256, "invalid subrange")
    if not z.is_bv(x): x = bv(x, hi+1)
    require(hi < x.size(), "out of bounds")
    return z.Extract(hi, lo, x)


def update(x, hi, lo, value):
    require(0 <= lo <= hi < x.size() and value.size() == hi-lo+1, "invalid slice write")
    if hi+1 < x.size(): value = z.Concat(sub(x, x.size()-1, hi+1), value)
    return z.Concat(value, sub(x, lo-1, 0)) if lo else value


def logical_not(x):
    return z.Not(x) if z.is_bool(x) else not x


def simple(x):
    if not z.is_expr(x):
        return x
    y = z.simplify(x)
    return True if z.is_true(y) else False if z.is_false(y) else y


class Split(Exception):
    pass


def symbol(k):
    return "z"+k.replace("z", "zz")


class Execution:
    def __init__(self, text, c, routine, values, decisions):
        name, args, self.code = parse(text, c)
        self.c = c
        require(name == (symbol(routine) if c else routine), "wrong execution routine")
        params = [k[1:].replace("zz", "z") if c else k for k in args]
        if routine.endswith("_float_convert_int"):
            require(params[-2:] == ["rounding", "is_unsigned"] and
                    values[4] == ENUM["FPConvOp_MOV_FtoI"], "unexpected FP arguments")
            values = (*values, None, None)
        env = dict(zip(params, values, strict=True))
        widths = dict(offset=64, bit_val=64 if c else 1, flags__arg=4, condition=4,
                      imm=16 if routine.endswith("_movewide") else env.get("datasize"),
                      tmask=env.get("datasize"), wmask=env.get("datasize"))
        self.env = {}
        self.types = {}
        for arg, key in zip(args, params, strict=True):
            x = env[key]
            if key in widths:
                require(0 <= x < 2**widths[key], "argument out of range")
                x = bv(x, widths[key])
            if key == "iszero": x = bool(x)
            self.env[arg] = x
        self.decisions = decisions
        self.guards = []
        self.events = []
        self.fuel = 10000
        self.undefined = 0

    def fresh(self, w):
        self.undefined += 1
        require(0 < w <= 256, "undefined width")
        return z.BitVec(f"undef_{self.c}_{self.undefined}", w)

    def predicate(self, x):
        x = simple(x)
        if type(x) in (int, bool):
            require(x in (0, 1), "non-Boolean condition")
            return bool(x)
        require(z.is_bool(x), "bad symbolic guard")
        if len(self.guards) == len(self.decisions):
            raise Split
        self.guards.append(x)
        return self.decisions[len(self.guards)-1]

    def read(self, k):
        if k in self.env:
            x = self.env[k]
            require(x is not None, "uninitialized "+k)
            return x
        if k == "undefined" and not self.c:
            return None
        if k in STATE:
            return STATE[k]
        if k.endswith(".bits"):
            return bv(self.read(k[:-5]), 64)
        if k.endswith((".zacctype", ".acctype")):
            return self.read(k.split(".")[0])
        if k.endswith((".ztup0", ".ztup1")):
            return self.read(k.split(".")[0])[int(k[-1])]
        if self.c:
            k = {"z_PC": "PC", "zPSTATE.zC": "PSTATE.C", "zPSTATE.zEL": "PSTATE.EL"}.get(
                k, k.removeprefix("z").replace("zz", "z"))
        if k in STATE:
            return STATE[k]
        require(k in ENUM, "unknown execution value "+k)
        return ENUM[k]

    def assign(self, k, x):
        if k in ("BTypeNext", "zBTypeNext") or k.startswith("zPSTATE."):
            field = "BTypeNext" if "." not in k else k.removeprefix("zPSTATE.z")
            require(field in ("BTypeNext", "N", "Z", "C", "V"), "unexpected system field")
            self.events.append((field, bv(x, 64)))
        elif self.c:
            require(k.split(".")[0] in self.env or re.fullmatch(r"zghz\d+", k),
                    "unexpected C write "+k)
        if self.types.get(k) == "bool":
            require(type(x) is bool or z.is_bool(x) or (type(x) is int and x in (0, 1)),
                    "non-Boolean write to "+k)
        self.env[k] = x

    def eval(self, t):
        op, *s = t
        if op == "var":
            return self.read(s[0])
        if op == "lit":
            n = int(s[0], 0)
            return bv(n, len(s[0])-2) if not self.c and s[0].startswith("0b") else n
        if op == "string":
            return s[0]
        if op == "call":
            return self.call(*s)
        if op == "undef":
            return self.fresh(self.eval(s[0]))
        if op == "block":
            self.run(s[0][:-1])
            return self.eval(s[0][-1][1])
        x = self.eval(s[0])
        if op == "if":
            return self.eval(s[1 if self.predicate(x) else 2])
        if op == "not":
            return logical_not(x)
        if op == "in":
            return x in [self.eval(y) for y in s[1][1]]
        if op in ("&&", "||") or (not self.c and op in ("&", "|") and not z.is_bv(x)):
            bit = self.predicate(x)
            return self.eval(s[1]) if bit == (op in ("&", "&&")) else bit
        y = self.eval(s[1])
        # C fixed-width operands occupy full uint64_t cells even when
        # the corresponding Sail value has fewer live bits.
        if self.c and op in ("<<", ">>"):
            require(type(y) is int and 0 <= y < 64, "shift out of range")
            if z.is_bv(x):
                x = bv(x, 64)
        if self.c and op in ("&", "|", "+", "-", "*", "==", "!=", "<", "<=", ">", ">="):
            if z.is_bv(x) or z.is_bv(y):
                if not (op in ("==", "!=") and z.is_bv(x) and z.is_bv(y) and x.size() == y.size()):
                    x, y = bv(x, 64), bv(y, 64)
                if op in ("<", "<=", ">", ">="):
                    return {"<": z.ULT, "<=": z.ULE, ">": z.UGT, ">=": z.UGE}[op](x, y)
        if self.c and type(x) is int and type(y) is int and op in ("+", "-", "*", "<<"):
            # Only exact arithmetic on small nonnegative machine operands
            # is admitted outside explicit bit-vector operations.
            require(0 <= x < 2**63 and 0 <= y < 2**63, "large machine operand")
            value = {"+": lambda: x+y, "-": lambda: x-y, "*": lambda: x*y, "<<": lambda: x << y}[op]()
            require(0 <= value < 2**63, "machine arithmetic overflow")
            return value
        match op:
            case "slice":
                return sub(x, y, self.eval(s[2]))
            case "@":
                return z.Concat(x, y)
            case "&":
                return x & y
            case "|":
                return x | y
            case "+":
                return x+y
            case "-":
                return x-y
            case "*":
                return x*y
            case "<<":
                return x * (1 << y)
            case ">>":
                require(0 <= y < 64, "shift out of range")
                return z.LShR(x, y) if z.is_bv(x) else x >> y
            case "==":
                return x == y
            case "!=":
                return x != y
            case "<=":
                return x <= y
            case ">=":
                return x >= y
            case ">":
                return x > y
            case "<":
                return x < y
        raise ValueError("unsupported operation "+op)


    def call(self, k, nodes):
        dst = None
        if self.c and nodes and nodes[0][0] == "ref":
            dst = nodes[0][1]
            nodes = nodes[1:]
        if self.c and k == "undefined_int" and nofold_active():
            require(dst is not None and nodes == (("var", "UNIT"),), "wrong undefined_int arguments")
            self.assign(dst, 0)
            return 0
        if self.c and nodes == (("var", "UNIT"),):
            nodes = ()
        args = [self.eval(t) for t in nodes]
        value = self.primitive(k, args)
        if dst:
            self.assign(dst, value)
            return 0
        return value

    def primitive(self, k, args):
        a, b, c, d = (args+[None]*4)[:4]
        if self.c:
            if k in ("RECREATE:lbits", "RECREATE:sail_int", "CREATE:lbits", "CREATE:sail_int") or (
                    k.startswith(("CREATE:ztuple_", "KILL:"))):
                return None
            if k in ("COPY:lbits", "COPY:sail_int", "INT64_C", "UINT64_C", "z__id",
                     "CONVERT_OF:sail_int:mach_int", "CONVERT_OF:mach_int:sail_int"):
                return a
            if k == "zundefined_GCSInstruction":
                return None
            if k == "UNDEFINED:lbits":
                return self.fresh(a)
            if k in ("CONVERT_OF:lbits:fbits", "CONVERT_OF:sbits:fbits"):
                require(c is True, "unexpected bit order")
                return bv(a, b)
            if k in ("CONVERT_OF:fbits:lbits", "CONVERT_OF:fbits:sbits",
                     "CONVERT_OF:sbits:lbits", "CONVERT_OF:lbits:sbits"):
                require(b is True and a.size() <= 64, "invalid conversion")
                return a
            if k == "update_fbits":
                return update(bv(a, 64), b, b, bv(c, 1))
            if k == "safe_rshift":
                require(a == 2**64-1 and 0 <= b <= 64, "invalid mask")
                return a >> b
            if k == "zneq_anyzIEMemOpz5zK":
                return a != b
            if k in ("eq_sbits", "eq_bool", "eq_int", "eq_zBranchType", "eq_zFPConvOp", "eq_zMoveWideOp"):
                return a == b
            if k in ("add_bits_int", "add_sbits", "add_int"):
                return a+b
            if k in ("sub_sbits", "sub_int"):
                return a-b
            if k == "mult_int":
                return a*b
            if k == "z_shl_int_general":
                return a*(1 << b)
            if k == "gt":
                return a > b
            if k == "gteq":
                return a >= b
            if k == "lt":
                return a < b
            if k == "lteq":
                return a <= b
            if k in ("and_bits", "and_sbits"):
                return a & b
            if k in ("or_bits", "or_sbits"):
                return a | b
            if k == "append":
                return z.Concat(a, b)
            if k == "vector_update_subrange_lbits":
                return update(a, b, c, d)
            if k in ("vector_subrange_lbits", "zinteger_subrange"):
                return sub(a, b, c)
            common = {"sail_assert": "assert", "not": "not_bool", "ediv_int": "DIV",
                      "not_bits": "not_vec", "not_sbits": "not_vec", "sign_extend": "SignExtend",
                      "zero_extend": "ZeroExtend", "xor_bits": "EOR", "xor_sbits": "EOR",
                      "max_int": "Max", "min_int": "Min", "sail_signed": "SInt",
                      "replicate_bits": "Replicate"}
            require(k in common or k.startswith("z"), "unknown C primitive "+k)
            k = common.get(k, k[1:].replace("zz", "z"))
        if k == "constraint":
            return a
        if k == "assert":
            require(simple(a) is True, "failed execution assertion")
            return 0
        if k == "not_bool":
            return logical_not(a)
        if k == "not_vec":
            return ~a
        if k == "DIV":
            return a//b
        if k == "EOR":
            return a ^ b
        if k == "Elem_read":
            return sub(a, (b+1)*c-1, b*c)
        if k == "Elem_set":
            return update(a, (b+1)*c-1, b*c, d)
        if k == "Zeros":
            return bv(0, a)
        if k == "Ones":
            return bv(-1, a)
        if k == "IsZero":
            return a == 0
        if k == "IsZeroBit":
            return z.If(a == 0, bv(1, 1), bv(0, 1))
        if k == "SignExtend":
            return z.SignExt(b-a.size(), a)
        if k == "ZeroExtend":
            require(b >= a.size(), "invalid extension")
            return bv(a, b)
        if k == "ROR":
            return z.RotateRight(a, b)
        if k == "Replicate":
            return z.RepeatBitVec(b, a)
        if k == "SInt":
            return z.BV2Int(a, is_signed=True)
        if k == "asl_Int":
            return z.BV2Int(a, is_signed=not b)
        if k == "Max":
            return z.If(a >= b, a, b)
        if k == "Min":
            return z.If(a <= b, a, b)
        if k == "PC_read":
            return STATE["PC"]
        if k == "HaveGCS":
            return False

        if k == "AddWithCarry" and type(c) is int:
            require(c in (0, 1), "invalid carry")
            args[2] = bv(c, 1)
        i = len(self.events)
        self.events.append((k, *args))
        if k in SINKS:
            return 0
        if k in ("HaveLSE2Ext", "BigEndian", "ConditionHolds", "IsMerging"):
            return z.Bool(f"test_{i}")
        if k == "AddWithCarry":
            return z.BitVec(f"sum_{i}", a.size()), z.BitVec(f"flags_{i}", 4)
        if k in ("X_read", "V_read", "ShiftReg", "ExtendReg", "Vpart_read", "Reduce"):
            width = args[-1]
        elif k in ("Mem_read", "Mem_read__1"):
            width = 8*b
        elif k in ("CreateAccDescGPR", "CreateAccDescASIMD", "SP_read", "FPCR_read"):
            width = 64
        else:
            raise ValueError("unsupported helper "+k)
        require(0 < width <= 256, "helper result size")
        return z.BitVec(f"reply_{i}", width)

    def run(self, code):
        i = 0
        while i < len(code):
            self.fuel -= 1
            require(self.fuel > 0, "execution budget")
            op, *s = code[i]
            i += 1
            if op == "declare":
                self.env[s[0]] = None
                self.types[s[0]] = s[1]
            elif op == "assign":
                self.assign(s[0], self.eval(s[1]))
            elif op == "replace":
                (_, (_, name), hi, lo), expr = s
                self.assign(name, update(self.read(name), self.eval(hi), self.eval(lo), self.eval(expr)))
            elif op == "tuple":
                names, value, scope = s
                for name, x in zip(names, self.eval(value), strict=True):
                    if name != "_":
                        self.assign(name, x)
                self.run(scope)
            elif op == "flags":
                flags = self.eval(s[0])
                for j, key in enumerate("NZCV"):
                    self.events.append((key, bv(sub(flags, 3-j, 3-j), 64)))
            elif op == "match":
                val = self.eval(s[0])
                for pat, arm in s[1]:
                    if pat == "_" or self.predicate(val == self.read(pat)):
                        self.run(arm)
                        break
                else:
                    raise ValueError("unmatched enumeration")
            elif op == "if":
                self.run(s[1 if self.predicate(self.eval(s[0])) else 2])
            elif op == "each":
                j, lo, hi, block = s
                for val in range(self.eval(lo), self.eval(hi)+1):
                    self.env[j] = val
                    self.run(block)
            elif op == "test":
                if not self.predicate(self.eval(s[0])):
                    i = s[1]
            elif op == "jump":
                i = s[0]
            elif op == "eval":
                self.eval(s[0])
            elif op == "return":
                require(self.eval(s[0]) == 0, "bad unit return")
                return True
            else:
                raise ValueError("unexpected statement "+op)
        return False



def equal(x, y, label):
    x, y = simple(x), simple(y)
    if z.is_expr(x) and z.is_expr(y):
        require(x.sort() == y.sort(), "sort mismatch in "+label)
        if x.eq(y): return
        solver = z.Solver()
        solver.set(timeout=5000)
        solver.add(x != y)
        require(solver.check() == z.unsat, "symbolic difference in "+label)
    else:
        require(not z.is_expr(x) and not z.is_expr(y) and x == y,
                f"different {label} {x} {y}")


def compare(texts, name, args, *, emit=None):
    paths, counts = 0, Counter()
    work = [()]
    while work:
        bits = work.pop()
        left, right = [Execution(text, c, name, args, bits) for c, text in enumerate(texts)]
        try:
            for run in (left, right):
                require(run.run(run.code) == run.c, "bad return")
        except Split:
            require(len(bits) < 16, "too many branches")
            work.extend([bits+(True,), bits+(False,)])
            continue
        require(len(left.guards) == len(right.guards) == len(bits), "different branch counts")
        for x, y in zip(left.guards, right.guards, strict=True):
            equal(x, y, "branch")
        require(left.events and len(left.events) == len(right.events),
                "event count "+str([[e[0] for e in side.events] for side in (left, right)]))
        for a, b in zip(left.events, right.events, strict=True):
            require(a[0] == b[0], f"different effects {a[0]} {b[0]}")
            for j, (x, y) in enumerate(zip(a[1:], b[1:], strict=True)):
                equal(x, y, f"{a[0]} argument {j}")
            counts[a[0]] += 1
        if emit is not None:
            emit(bits, left, right)
        paths += 1
    return paths, counts


# Preserve unsimplified solver trees, literal widths and concrete types.
# Branch selection and validation belong to the branch_terms reader.
RecordKind = Enum("RecordKind", "PRET PRETAA PRETAB")


class RecordFault(Exception):
    """Stop the Sail execution at a record helper assumed to raise."""


class Feature(Execution):
    """Interpret the dispatch and control flow around opaque GCS helpers."""

    def __init__(self, text, c, routine, args, have, enabled, fault=False):
        super().__init__(text, c, routine, args, ())
        self.have, self.enabled, self.fault = have, enabled, fault
        self.probes = []
        self.exception = False
        self.checks = []

    def read(self, key):
        if self.c and key == "have_exception":
            self.checks.append((len(self.events), self.exception))
            return self.exception
        for kind in RecordKind:
            if key == ("z" if self.c else "")+"GCSInstType_"+kind.name:
                return kind
        return super().read(key)

    def primitive(self, name, args):
        fn = name.removeprefix("z") if self.c else name
        if fn == "HaveGCS":
            self.probes.append(("have", len(self.events), *args))
            return self.have
        if fn == "GCSPCREnabled":
            self.probes.append(("enabled", len(self.events), *args))
            return self.enabled
        if fn in ("AddGCSRecord", "LoadCheckGCSRecord", "GetCurrentGCSPointer", "SetCurrentGCSPointer"):
            self.events.append((fn, *args))
            if fn in ("AddGCSRecord", "LoadCheckGCSRecord") and self.fault:
                if not self.c:
                    raise RecordFault
                self.exception = True
            if fn == "LoadCheckGCSRecord":
                return z.BitVec("checked_target", 64)
            if fn == "GetCurrentGCSPointer":
                return z.BitVec("gcs_pointer", 64)
            return 0
        return super().primitive(name, args)


def _expression(x):
    if isinstance(x, RecordKind):
        return ["record", x.name]
    if not z.is_expr(x):
        return x
    if z.is_bv_value(x):
        return ["bv", x.size(), x.as_long()]
    decl = x.decl()
    if decl.kind() == z.Z3_OP_UNINTERPRETED:
        require(x.num_args() == 0, "unexpected uninterpreted function")
        if z.is_bool(x):
            return ["bool", decl.name()]
        return ["var", x.size(), decl.name()]
    return [decl.name(), *([x.params()] if x.params() else []), *map(_expression, x.children())]


def _calls(events):
    return [list(map(_expression, call)) for call in events]


def _ordinary(pair, name, args, tag, terms):
    sides = [[], []]

    def record(bits, left, right):
        terms.record(bits, left, right)
        for result, state in zip(sides, (left, right), strict=True):
            result.append([bits, _calls(state.events), list(map(_expression, state.guards))])

    report = compare(pair, name, args, emit=record)
    # Keep node sharing for the independent event templates, separate
    # from the expression trees consumed by the operand reader.
    terms.save(tag, args)
    return sides, report, terms.requests[0]


def _features(pair, name, args, profiles):
    result = []
    for c, text in enumerate(pair):
        for profile in profiles:
            state = Feature(text, c, name, args, *profile)
            try:
                returned = state.run(state.code)
            except RecordFault:
                returned = "fault"
            result.append([returned, state.exception, _calls(state.probes), state.checks,
                           [[[], _calls(state.events), list(map(_expression, state.guards))]]])
    return result


def branch_states(jobs):
    if __package__:
        from . import decode_bodies as bodies
    else:
        import decode_bodies as bodies
    results = []
    for tag, values, pair, ordinary, profiles in jobs:
        name, args = bodies.ROUTINES[tag-1], tuple(values)
        try:
            observed = _ordinary(pair, name, args, tag, bodies.EffectObservations()) if ordinary else None
            results.append([observed, _features(pair, name, args, profiles)])
        except ValueError as error:
            results.append(str(error))
    return [z.get_version_string(), results]


def _expressions(tests):
    def expression(node):
        if not isinstance(node, list):
            return node
        op, *parts = node
        args = list(map(expression, parts))
        if op == "var":
            return z.BitVec(*args)
        if op == "bool":
            return z.Bool(*args)
        if op == "val":
            return z.BitVecVal(*args)
        left, right = args
        if op == "bit":
            return z.Extract(left, left, right) == 1
        if op == "+":
            return left + right
        if op == "&":
            return left & right
        raise ValueError("unknown symbolic expression "+op)

    def tree(node):
        return _expression(expression(node))

    return [[c, [[bits, [list(map(tree, call)) for call in calls], list(map(tree, guards))]
                 for bits, calls, guards in cases]] for c, cases in tests]


if __name__ == "__main__":
    import json
    from pathlib import Path
    import sys
    import decode_bodies as bodies

    mode, *paths = sys.argv[1:]
    if mode in ("--expressions", "--states"):
        path, = paths
        jobs = json.loads(Path(path).read_bytes())
        result = _expressions(jobs) if mode == "--expressions" else branch_states(jobs)
    else:
        raise ValueError("unknown symbolic observation")
    sys.stdout.buffer.write(bodies.canonical(result))
