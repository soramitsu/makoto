"""Evaluate the reached control helpers with a symbolic 64-bit target.

The target can only be sliced, extended, copied or passed to the named
helpers. A read of its selected bit consumes a single abstract Boolean.
All assignments and branch choices are recovered from the parsed bodies.
"""
from dataclasses import dataclass
from hashlib import sha256
from itertools import product
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from core_binding import check, read_regular
sys.path.pop(0)

if __package__:
    from . import decode_syntax as syntax
else:
    import decode_syntax as syntax

PINS = {
    "old": ("a15d6bc3a15c68d0b01ad6672d6253167bee55249dc643932b23d780a852aeb9",
            "38075544764aad72cee5644e00f9b1e03d38d022ec469c7a602baf79b505ebd0",
            "76a2a1a8288f84582d978f18684331776d2057350646ff5553f9db0c6b20e344"),
    "new": ("fd821c10dc096e4c4e5191f57aae5c73c6c90a686d7173509657b7f7dd379ee7",
            "8398ea2afc1a73d3b30c6a4106475986c65482eaa2b362c41027b2ae936cc494",
            "04a7da0f6e7dcd9ab7a8da81a60389867ceaccba58c6c31264445fec3ef940f9"),
}
SIGNATURES = {
    "BranchTo": ("(target, branch_type, branch_conditional)",
                 "unit zBranchTo(lbits ztarget, enum zBranchType zbranch_type, bool zbranch_conditional)"),
    "BranchNotTaken": ("(branchtype, branch_conditional)",
                       "unit zBranchNotTaken(enum zBranchType zbranchtype, bool zbranch_conditional)"),
    "AArch64_BranchAddr": ("(vaddress, el)", "uint64_t zAArch64_BranchAddr(uint64_t zvaddress, uint64_t zel)"),
    "AddrTop": ("(address, IsInstr, el)",
                "void zAddrTop(sail_int *zcbz3776, uint64_t zaddress, bool zIsInstr, uint64_t zel)"),
    "UsingAArch32": ("()", "bool zUsingAArch32(unit zgsz31141)"),
    "HaveBRBExt": ("()", "bool zHaveBRBExt(unit zgsz31827)"),
    "HaveStatisticalProfiling": ("()", "bool zHaveStatisticalProfiling(unit zgsz31828)"),
    "Hint_Branch": ("hint", "unit zHint_Branch(enum zBranchType zhint)"),
}
KINDS = {"BranchType_DIR": 128, "BranchType_DIRCALL": 129, "BranchType_RET": 130,
         "BranchType_INDIR": 131, "BranchType_INDCALL": 132, "BranchType_RESET": 133}
GLOBALS = {"_PC": "pc", "__BranchTaken": "taken", "Branchtypetaken": "hint"}


def inputs(directory, revision):
    parts = []
    for name, pin in zip(("v8_base", "stubs", "fetch"), PINS[revision], strict=True):
        raw = read_regular(directory/(name+".sail"), 2 << 20, "missing "+name)
        check(sha256(raw).hexdigest() == pin, "wrong "+revision+" "+name)
        parts.append(raw.decode())
    return parts


def extract(parts, c):
    result = {}
    for name, (args, generated) in SIGNATURES.items():
        data = parts[1 if name == "Hint_Branch" and not c else 0]
        head = generated+"\n{" if c else "function "+name+" "+args+" = {"
        start = data.find("\n"+head)
        check(start != -1 and data.find("\n"+head, start+1) == -1, "missing or duplicated "+name)
        result[name] = data[start+1:data.index("\n}", start+len(head))+2]
    # Read the normal continuation after CheckResetCatch. The C assignment
    # in the original snapshot writes a local with a different spelling.
    if c:
        read = "eq_zBranchType(zBranchtypetaken, zBranchType_RESET)"
        pattern = r"zCheckResetCatch\(UNIT\);.{0,700}?\b(zBranch(?:typetaken|Taken)) = zBranchType_UNKNOWN;"
        check(parts[0].count("enum zBranchType zBranchTaken;") == 1, "reset local")
    else:
        read = "if Branchtypetaken == BranchType_RESET then {"
        pattern = r"CheckResetCatch\(\);\s*(Branch(?:typetaken|Taken)) = BranchType_UNKNOWN"
    fetch = parts[-1]
    check(fetch.count(read) == 1, "missing reset guard")
    (dest,) = re.findall(pattern, fetch[fetch.index(read):fetch.index(read)+1500], re.S)
    # Check every occurrence in these three pinned Sail files or in
    # the entire generated translation unit for unexpected readers.
    uses = [line.strip() for unit in parts for line in unit.splitlines() if "Branchtypetaken" in line]
    if c:
        expected = ["// register Branchtypetaken", "enum zBranchType zBranchtypetaken;",
                    "zgaz3311500 = "+read+";", "zBranchtypetaken = zundefined_BranchType(UNIT);"]
        if dest == "zBranchtypetaken":
            expected += ["zBranchtypetaken = zhint;", "zBranchtypetaken = zBranchType_UNKNOWN;"]
    else:
        expected = ["register Branchtypetaken : BranchType", read]
        if dest == "Branchtypetaken":
            expected += ["Branchtypetaken = hint;", "Branchtypetaken = BranchType_UNKNOWN"]
    check(sorted(uses) == sorted(expected), "changed branch-type readers or writers")
    result["reset"] = dest.removeprefix("z")
    return result


def parse(name, text, c):
    args, generated = SIGNATURES[name]
    head = generated+"\n" if c else "function "+name+" "+args+" = "
    check(text.startswith(head), "wrong function "+name)
    body = text[len(head):]
    if c and name == "AddrTop":
        check(body.count("(*(&zcbz3776))") == 3, "unexpected output alias")
        body = body.replace("(*(&zcbz3776))", "&zcbz3776")
    reader = syntax.Reader(body, c)
    reader.execution = False
    block = reader.block()
    check(reader.peek() == "<end>", "trailing statements")
    params = args.strip("()").split(", ") if args != "()" else []
    return params, syntax.flatten(block)


@dataclass(frozen=True)
class Word:
    # width before the final 64-bit extension, followed by the extension kind
    width: int = 64
    sign: bool = False

    def low(self, hi, lo):
        check(lo == 0 and 0 <= hi < self.width and not self.sign, "invalid low slice")
        return Word(hi+1)


@dataclass(frozen=True)
class Ref:
    name: str


@dataclass(frozen=True)
class Config:
    el: int
    host: bool
    regime32: bool
    tbi: bool
    bit: bool

    def index(self):
        return 31 if self.regime32 else (55 if self.tbi else 63)


class Run:
    def __init__(self, c, procs, config):
        self.c = c
        self.procs = procs
        self.config = config
        self.events = []
        self.calls = []
        self.depth = 0

    def execute(self, name, values):
        self.depth += 1
        check(self.depth <= 8, "recursive branch helper")
        names, steps = self.procs[name]
        self.calls.append(name)
        c = self.c
        prefix = "z" if c else ""
        cfg = self.config
        types = {}
        env = {prefix+k: v for k, v in zip(names, values, strict=True)}
        constants = {"true": True, "false": False, "N": 64,
                     "PSTATE.EL": cfg.el, "PSTATE.nRW": 0, "EL0": 0, "EL1": 1,
                     "FEAT_SPE": "SPE", "FEAT_BRBE": "BRBE", **KINDS}
        if c:
            constants = {"z"+k.replace(".", ".z"): v for k, v in constants.items() if k not in ("true", "false", "N")}
            constants.update(UNIT=0, true=True, false=False)

        def read(k):
            x = env.get(k, constants.get(k))
            check(x is not None, "unset branch variable "+k)
            return x

        def write(k, x):
            short = k.removeprefix(prefix)
            if short in GLOBALS:
                self.events.append((GLOBALS[short], x))
                return
            check(not c or k in env or k == "zcbz3776" and name == "AddrTop", "unknown destination "+k)
            if types.get(k) == "bool":
                check(type(x) is bool or type(x) is int and x in (0, 1), "Boolean conversion "+k)
            env[k] = x

        def select(word, pos):
            check(word == Word() and pos == cfg.index(), "wrong selected bit")
            return int(cfg.bit)

        def evaluate(node):
            op, *xs = node
            if op == "lit":
                return int(xs[0], 0)
            if op == "var":
                return read(xs[0])
            if op == "string":
                return xs[0]
            if op == "ref":
                return Ref(xs[0])
            if op == "slice":
                word, hi, lo = map(evaluate, xs)
                return select(word, hi) if hi == lo else word.low(hi, lo)
            if op in ("&", "|"):
                first = evaluate(xs[0])
                check(type(first) is bool and not c, "expected Sail boolean")
                if first == (op == "|"):
                    return first
                return evaluate(xs[1])
            if op in ("==", "<", "<="):
                a, b = map(evaluate, xs)
                check(type(a) in (int, bool) and type(b) in (int, bool), "non-scalar comparison")
                return {"==": a == b, "<": a < b, "<=": a <= b}[op]
            check(op == "call", "unknown expression "+op)
            fn, params = xs
            args = tuple(map(evaluate, params))
            if fn == "return":
                return args[0] if args else 0
            if fn in ("UINT64_C", "INT64_C", "constraint"):
                val, = args
                return val
            if fn in ("not", "not_bool"):
                val, = args
                check(type(val) is bool, "invalid negation")
                return not val
            if fn in ("assert", "sail_assert"):
                check(args[0] is True, "failed model assertion")
                return 0
            if fn in ("RECREATE:sail_int", "RECREATE:lbits"):
                ref, = args
                check(re.fullmatch(r"zghz\d+", ref.name) and ref.name not in env, "invalid scratch")
                env[ref.name] = None
                return 0
            if fn in ("CONVERT_OF:sail_int:mach_int", "COPY:sail_int", "z__id", "length_lbits"):
                ref, x = args
                write(ref.name, x.width if fn == "length_lbits" else x)
                return 0
            if fn in ("CONVERT_OF:lbits:fbits", "CONVERT_OF:sbits:fbits"):
                x, width, direction = args[-3:]
                check(width == 64 and direction is True and
                      (isinstance(x, Word) or x == 0 and name == "BranchNotTaken"), "bad bits import")
                if len(args) == 4:
                    write(args[0].name, x)
                    return 0
                return x
            if fn in ("CONVERT_OF:fbits:lbits", "CONVERT_OF:sbits:lbits", "CONVERT_OF:lbits:sbits"):
                x, direction = args[-2:]
                check(direction is True and isinstance(x, Word), "bad bits export")
                if len(args) == 3:
                    write(args[0].name, x)
                    return 0
                return x
            if fn == "vector_subrange_lbits":
                ref, x, hi, lo = args
                write(ref.name, x.low(hi, lo))
                return 0
            if fn in ("SignExtend", "ZeroExtend", "sign_extend", "zero_extend"):
                x, n = args[-2:]
                check(n == 64 and not x.sign, "bad extension")
                answer = Word(x.width, fn in ("SignExtend", "sign_extend"))
                if c:
                    write(args[0].name, answer)
                    return 0
                return answer
            if fn == "bitvector_access":
                return select(*args)
            if fn == "update_fbits":
                check(args[:2] == (0, 0) and args[2] in (0, 1), "flag construction")
                return args[2]
            if fn in ("eq_int", "lteq", "lt", "eq_zBranchType"):
                x, y = args
                check(type(x) is int and type(y) is int, "expected integer comparison")
                return {"eq_int": x == y, "lteq": x <= y, "lt": x < y, "eq_zBranchType": x == y}[fn]
            short = fn.removeprefix(prefix)
            if short in self.procs:
                if c and short == "AddrTop":
                    ref, *rest = args
                    write(ref.name, self.execute(short, rest))
                    return 0
                return self.execute(short, () if c and args == (0,) and not self.procs[short][0] else args)
            if short in ("HaveAArch32", "HaveAArch64", "IsInHost"):
                check(args == ((0,) if c else ()), "unexpected system argument")
                return cfg.host if short == "IsInHost" else True
            if short == "IsFeatureImplemented":
                check(args == ({"HaveBRBExt": "BRBE", "HaveStatisticalProfiling": "SPE"}[name],),
                      "unexpected profiling feature")
                return True
            if short == "__UNKNOWN_bits":
                check(name == "BranchNotTaken" and args == (64,), "undefined bits")
                return 0  # Chosen value is irrelevant to the disabled sampling path.
            if short in ("BRBEBranch", "SPEBranch"):
                self.events.append((short, args))
                return 0
            if short in ("HaveEL", "S1TranslationRegime"):
                check(args == (cfg.el,), "wrong EL")
                return True if short == "HaveEL" else "regime"
            if short == "ELUsingAArch32":
                check(args == ("regime",), "wrong regime")
                return cfg.regime32
            if short == "EffectiveTBI":
                check(args == (Word(), True, cfg.el), "TBI arguments")
                return int(cfg.tbi)
            if short == "sail_branch_announce":
                width, x = args
                check(width == 64 and isinstance(x, Word), "bad announcement")
                self.events.append(("announce", x))
                return 0
            raise ValueError("unsupported procedure "+fn)

        result = None
        i = 0
        while i < len(steps):
            op, *xs = steps[i]
            i += 1
            if op == "declare":
                k, ty = xs
                check(k not in env and k not in constants, "shadowed local")
                env[k] = None
                types[k] = ty
            elif op == "assign":
                write(xs[0], evaluate(xs[1]))
            elif op == "return":
                result = evaluate(xs[0])
                break
            elif op == "eval":
                value = evaluate(xs[0])
                if xs[0][:2] == ("call", "return"):
                    result = value
                    break
            elif op in ("test", "jump"):
                check(i <= xs[-1] <= len(steps), "bad branch edge")
                if op == "jump":
                    i = xs[0]
                else:
                    test = evaluate(xs[0])
                    check(type(test) is bool, "bad condition")
                    if not test:
                        i = xs[1]
            else:
                raise ValueError("unsupported statement "+op)
        if c and name == "AddrTop":
            result = read("zcbz3776")
        check(result is not None, "missing return "+name)
        self.depth -= 1
        return result


def project(parts, c):
    """Recover the truth table and require that only the selected bit was used."""
    procs = {k: parse(k, parts[k], c) for k in SIGNATURES}
    if c:
        locals_ = [(name, st) for name, (_, body) in procs.items() for st in body
                   if st[0] == "declare"]
        check(len(locals_) == 75 and sha256(json.dumps(locals_).encode()).hexdigest() ==
              "4a601c4af7afd3ad0126c53906e64684b474a052d667669050dcdc1e261a389a",
              "changed C locals")
    return project_parsed(procs, parts["reset"], c)


def project_parsed(procs, dest, c):
    """Interpret an already authenticated set of parsed branch helpers."""
    check(procs.keys() == SIGNATURES.keys(), "missing branch helpers")
    table = []
    hints = set()
    visits = set()
    for el, host, regime32, tbi, bit in product(range(4), *([[False, True]]*4)):
        cfg = Config(el, host, regime32, tbi, bit)
        run = Run(c, procs, cfg)
        top = run.execute("AddrTop", (Word(), True, el))
        check(top == cfg.index() and not run.events, "wrong address top")
        transformed = run.execute("AArch64_BranchAddr", (Word(), el))
        check(isinstance(transformed, Word) and not run.events, "address computation")
        table.append((top, transformed.width, transformed.sign))
        for kind, cond in [(128, True), (128, False), (129, False), (130, False), (133, False)]:
            branch = Run(c, procs, cfg)
            check(branch.execute("BranchTo", (Word(), kind, cond)) == 0, "branch return")
            trace = branch.events
            writes = trace[:1] == [("hint", kind)]
            hints.add(writes)
            record = [] if kind == 133 else [("BRBEBranch", (kind, cond, transformed))]
            check(trace[int(writes):] == record + [
                ("SPEBranch", (Word(), kind, cond, True)),
                ("announce", transformed), ("pc", transformed), ("taken", True)],
                "changed branch arguments, updates or order")
            check(branch.calls.count("Hint_Branch") == 1, "hint invocation")
            visits.update(branch.calls)
        fall = Run(c, procs, cfg)
        check(fall.execute("BranchNotTaken", (128, True)) == 0 and
              fall.events == [("SPEBranch", (0, 128, True, False))], "changed fallthrough")
        visits.update(fall.calls)
    check(len(hints) == 1 and visits == procs.keys(), "inconsistent helper coverage")
    check(dest in ("Branchtypetaken", "BranchTaken"), "reset write")
    return {"table": table, "hint": hints.pop(), "reset": dest == "Branchtypetaken"}


def profile(data, c):
    """Pin the reviewed disabled-recording paths. These are assumed summaries."""
    bodies = []
    for name in ("BRBEBranch", "SPEBranch", "SPEBranch__1"):
        head = ("unit z" if c else "function ") + name + ("(" if c else " (")
        starts = [m.start()+1 for m in re.finditer("\n"+re.escape(head), data)
                  if not data[m.end():data.index("\n", m.end())].endswith(";")]
        start, = starts
        bodies.append(data[start:data.index("\n}", start)+2])
    pin = sha256("\n".join(bodies).encode()).hexdigest()
    check(pin == ("ce8399dbdc6adb85e4df2b611af7b87b1d47066ed9067a74420af10d7f93b802" if c else
                  "0bcef248adc9b1daf7756e856cb67db60ce5f0a137efd4608c65691a41712474"),
          "different recording or profiling helpers")
    record, wrapper, sampling = bodies
    if c:
        check("zbranch_valid = zBranchRecordAllowed(zgaz31697);" in record and
              "z__last_branch_valid = zbranch_valid;" in record and
              "zis_isb = false;" in wrapper and
              "zSPEBranch__1(ztarget, zbranch_type, zconditional, ztaken_flag, zis_isb)" in wrapper and
              "zgaz31786 = zStatisticalProfilingEnabled(UNIT);" in sampling and
              "if (ztaken_flag) {\n          zSPESamplePreviousBranchAddressValid = false;" in sampling,
              "changed generated recording path")
        check(data.count(", zBranchType_RESET, zbranch_conditional);") == 2, "missing C reset")
    else:
        check("branch_valid : bool = BranchRecordAllowed(PSTATE.EL)" in record and
              "__last_branch_valid = branch_valid;" in record and "is_isb : bool = false;" in wrapper and
              "SPEBranch__1(target, branch_type, conditional, taken_flag, is_isb)" in wrapper and
              "if not_bool(StatisticalProfilingEnabled()) then {\n        if taken_flag then {\n"
              "            SPESamplePreviousBranchAddressValid = false" in sampling, "changed Sail recording path")
        check(data.count("BranchTo(rv, BranchType_RESET, branch_conditional)") == 2, "missing Sail reset")
    return pin
