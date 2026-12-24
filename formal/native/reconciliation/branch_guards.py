"""Project EL0 paths through the branch recording and profiling guards."""
import re

if __package__:
    from . import branch_profile as profile
else:
    import branch_profile as profile

check, digest, binding = profile.check, profile.digest, profile.binding
FIELDS = {"BranchRecordAllowed": "allow", "ProfilingBufferEnabled": "buffer",
          "StatisticalProfilingEnabled__1": "query", "StatisticalProfilingEnabled": "wrapper"}
OPS = {
    "not": "neg", "not_bool": "neg", "ELUsingAArch32": "level32", "HaveEL": "haveEL",
    "HaveStatisticalProfiling": "present", "UsingAArch32": "using32", "HaveRME": "rme",
    "EffectiveSCR_EL3_NS": "effective", "ProfilingBufferOwner": "owner",
    "ProfilingBufferEnabled": "buffer", "StatisticalProfilingEnabled__1": "query",
    "undefined_SecurityState": "uninit",
    "HaveBRBEv1p1": "blocked", "CurrentSecurityState": "blocked",
}
INPUTS = {
    "PSTATE.EL": "(.bits 0)", "PSTATE.zEL": "(.bits 0)", "EL3": "(.bits 3)",
    "SS_Secure": "(.security 0)", "SS_NonSecure": "(.security 1)", "SS_Realm": "(.security 2)",
    "false": "(.bit false)", "true": "(.bit true)", "UNIT": ".unit", "undefined": ".unset",
    "BRBFCR_EL1": ".fcr", "MDCR_EL3": ".mdcr", "SCR_EL3": ".scr",
    "PMBLIMITR_EL1": ".limit", "PMBSR_EL1": ".status",
}
READS = {
    ("BRBFCR_EL1", "PAUSED"): "paused", ("MDCR_EL3", "SBRBE"): "sbrbe",
    ("MDCR_EL3", "E3BREC"): "blocked", ("MDCR_EL3", "E3BREW"): "blocked",
    ("SCR_EL3", "NSE"): "high", ("SCR_EL3", "NS"): "low",
    ("PMBLIMITR_EL1", "E"): "limitEnabled", ("PMBSR_EL1", "S"): "blocked",
}


def bodies(raw, c):
    parts = {}
    for name, field in FIELDS.items():
        if c:
            start = b"\nbool z"+name.encode()+b"("
            check(raw.count(start) == 2, "different prototype count "+name)
            i = raw.rindex(start)+1
        else:
            start = b"\nfunction "+name.encode()+b" "
            check(raw.count(start) == 1, "ambiguous Sail helper "+name)
            i = raw.index(start)+1
        parts[field] = raw[i:raw.index(b"\n}", i)+2]
    return parts


def verify(reference, candidate):
    for name, field in FIELDS.items():
        key = "z"+name
        old, new = reference[field], candidate[field]
        if key in binding.NAMES:
            binding.correspond(key, old, new)
        else:
            # The buffer helper has no static scratch, generated control
            # transfers to other functions, or assertion locations.
            check(field == "buffer" and not binding.SLOT.search(old), "unexpected buffer scratch")
            binding.bindings(old)
            binding.bindings(new)
            adjusted = binding.adjusted_body(key, old, new)
            change = binding.census.correspond(adjusted, new)
            check(binding.tokens(binding.rename(adjusted, change)) == binding.tokens(new), "changed buffer guard")


def split(raw, field, c):
    text = raw.decode()
    name, = [n for n, k in FIELDS.items() if k == field]
    by_el = field in ("allow", "query")
    if c:
        header, code = text.split("\n", 1)
        args = r"uint64_t (zel)" if by_el else r"unit (zgsz3\d+)"
        match = re.fullmatch(r"bool z"+name+r"\("+args+r"\)", header)
        check(match, "wrong C signature "+name)
        return code, match[1]
    header = "function "+name+(" el" if by_el else " ()")+" = "
    check(text.startswith(header), "wrong Sail signature "+name)
    body = text[len(header):]
    if by_el:
        # A stopped continuation has no successors in this fragment.
        marker = "\n    match el {" if field == "allow" else "\n    let tge_set : bool"
        check(body.count(marker) == 1, "unexpected Sail continuation")
        body = body[:body.index(marker)] + "\n    stop_guard_path()\n}"
    return body, "el" if by_el else "unused"


def program(raw, field, c):
    text, arg = split(raw, field, c)
    parser = profile.Reader(text, c)
    parser.execution = False
    block = list(parser.block())
    check(parser.peek() == "<end>", "trailing guard statements")
    if not c and field == "buffer":
        (i,) = [i for i, row in enumerate(block) if row[0] == "match"]
        _, value, arms = block[i]
        check([key for key, _ in arms] == ["SS_Secure", "SS_NonSecure", "SS_Realm", "_"],
              "unexpected owner selection")
        rest = arms[-1][1]
        for key, body in reversed(arms[:-1]):
            rest = (("if", ("==", value, ("var", key)), body, rest),)
        block[i:i+1] = rest
    flat = profile.syntax.flatten(block)
    cuts = []
    if c and field in ("allow", "query"):
        # Locate the last early return via the guard enclosing SBRBE
        # or the buffer condition. Preserve the actual goto/cleanup path.
        end, fallback = [i for i, row in enumerate(flat) if row[0] == "return"]
        check(end+1 == fallback == len(flat)-1, "changed guard return epilogue")
        getter = "z_get_MDCR_EL3_Type_SBRBE" if field == "allow" else "zProfilingBufferEnabled"
        last = max(i for i, row in enumerate(flat)
                   if row[0] == "assign" and row[2][:2] == ("call", getter))
        # The first assignment to the return cell after the last
        # operand of this test is the exit that bypasses the tail.
        result = flat[end][1]
        check(result[0] == "var", "missing guard result")
        assigned = next(i for i in range(last+1, end) if flat[i][:2] == ("assign", result[1]))
        ((_, follow),) = profile.enclosing(flat, assigned)
        check(follow < end, "missing guard fall-through")
        cuts = [[follow, end]]
    return arg, flat, cuts


class Lower:
    def __init__(self, c, arg):
        self.env = {arg: 0}
        self.c = c

    def slot(self, name, fresh=False):
        if fresh:
            check(name not in self.env, "ambiguous local "+name)
            self.env[name] = len(self.env)
        check(name in self.env, "unbound guard variable "+name)
        return str(self.env[name])

    def short(self, name):
        return name.removeprefix("z") if self.c else name

    def expr(self, node):
        op, *args = node
        if op == "var":
            name, = args
            if name in self.env:
                return ".get "+self.slot(name)
            key = self.short(name)
            if self.c and "." in name and key not in INPUTS:
                pair, member = name.split(".")
                sel = {"ztup0": "first", "ztup1": "second"}[member]
                return ".op ."+sel+" [.get "+self.slot(pair)+"]"
            check(key in INPUTS, "unknown guard input "+key)
            return ".lit "+INPUTS[key]
        if op == "lit":
            check(args[0] in ("0b0", "0b1", "0b00", "0b01", "0b11"), "unexpected guard literal")
            return ".lit (.bits "+str(int(args[0], 2))+")"
        if op == "slice":
            reg, hi, lo = args
            check(not self.c and reg[0] == hi[0] == "var" and hi == lo, "unexpected field read")
            return ".op ."+READS[reg[1], hi[1]]+" ["+self.expr(reg)+"]"
        if op == "|" and self.c:
            combined, low = args
            check(combined[0] == "<<" and combined[2] == ("lit", "1"), "unexpected state bits")
            args = (combined[1], low)
            op = "@"
        if op in ("&", "|"):
            return (".both" if op == "&" else ".either")+"".join(" ("+self.expr(a)+")" for a in args)
        if op in ("==", "!=", "@"):
            tag = {"==": "eq", "!=": "ne", "@": "concat"}[op]
        else:
            check(op == "call", "unsupported guard expression "+str(node))
            name, args = args
            if name == "UINT64_C":
                lit, = args
                return self.expr(lit)
            key = self.short(name)
            if key.startswith("_get_"):
                reg, field = key[5:].split("_Type_")
                check(args == (("var", "z"+reg),), "wrong field operand")
                tag = READS[reg, field]
            else:
                tag = "eq" if name == "eq_zSecurityState" else OPS[key]
        return ".op ."+tag+" ["+",".join(map(self.expr, args))+"]"

    def emit(self, row):
        match row:
            case ("declare", key, ty):
                check(ty in ("bool", "unit", "uint64_t", "enum:zSecurityState",
                             "struct:ztuple_z8z5enumz0zzSecurityStatezCz0z5bv2z9"), "guard type")
                return ".decl "+self.slot(key, True)
            case ("assign", key, value, _):
                e = self.expr(value)
                new = not self.c and key not in self.env and value == ("var", "undefined")
                return ".put "+self.slot(key, new)+" ("+e+")"
            case ("tuple", (a, b), expr, ()):
                return ".bindPair "+self.slot(a)+" "+self.slot(b)+" ("+self.expr(expr)+")"
            case ("test", cond, k):
                return ".test ("+self.expr(cond)+") "+str(k)
            case ("jump", k):
                return ".jump "+str(k)
            case ("return", expr) | ("eval", ("call", "return", (expr,))):
                return ".done ("+self.expr(expr)+")"
            case ("stop",) | ("eval", ("call", "sail_match_failure" | "stop_guard_path", _)):
                return ".stop"
            case ("eval", ("lit", "0")):  # Wildcard outside the three supported security owners.
                return ".stop"
        raise ValueError("unexpected guard instruction "+repr(row))


def project(raw, field, c):
    arg, flat, cuts = program(raw, field, c)
    lower = Lower(c, arg)
    code = [lower.emit(r) for r in profile.compact(flat, cuts)]
    return code, dict(raw=digest(raw), emitted=len(code), parsed=len(flat), cuts=cuts)


def table(parts, c):
    programs, info = {}, {}
    for field, raw in parts.items():
        programs[field], info[field] = project(raw, field, c)
    return programs, info

ACCESS = (("BRBFCR_EL1", "PAUSED"), ("MDCR_EL3", "SBRBE"),
          ("PMBLIMITR_EL1", "E"), ("PMSIDR_EL1", "PBT"))


def ranges(raw):
    entries = []
    for reg, field in ACCESS:
        marker = b"\nbitfield "+reg.encode()+b"_Type : bits(64) ="
        check(raw.count(marker) == 1, "different bitfield "+reg)
        begin = raw.index(marker)+len(marker)
        body = raw[begin:raw.index(b"}", begin)+1].decode()
        (hi, lo), = re.findall(r"\b"+field+r"\s*:\s*(\d+)\.\.(\d+)\b", body)
        entries.append([int(hi), int(lo)])
    return entries


def shifts(raw):
    bodies, entries = {}, []
    for reg, field in ACCESS:
        name = "z_get_"+reg+"_Type_"+field
        header = ("\nuint64_t "+name+"(struct z"+reg+"_Type zv)\n").encode()
        check(raw.count(header) == 1, "ambiguous field reader "+name)
        i = raw.index(header)+1
        text = raw[i:raw.index(b"\n}", i)+2]
        binding.bindings(text)
        parser = profile.Reader(text[len(header)-1:].decode(), True)
        prog = profile.syntax.flatten(parser.block())
        check(parser.peek() == "<end>", "trailing accessor code")
        out, tmp, read, calc, ret, fallback = prog
        check(out[0::2] == tmp[0::2] == ("declare", "uint64_t") and out[1] != tmp[1] and
              read == ("assign", tmp[1], ("var", "zv.zbits"), False) and
              calc[:2] == ("assign", out[1]) and ret == ("return", ("var", out[1])) and
              fallback == ("return", ("call", "UINT64_C", (("lit", "0xdeadc0de"),))),
              "changed accessor control "+name)
        match calc[2]:
            case ("&", ("call", "safe_rshift", (("var", "UINT64_MAX"), ("-", ("lit", "64"), ("lit", width)))),
                  (">>", ("var", word), ("call", "INT64_C", (("lit", shift),)))):
                check(word == tmp[1], "wrong register shift")
                entries.append([int(width), int(shift)])
            case _:
                raise ValueError("unexpected shift or mask "+name)
        bodies[name] = text
    return entries, bodies


def controls(parts, rows, c):
    if c:
        changes = [
            ("allow", "Access", "(zgaz31370 == UINT64_C(0b00))", "(zgaz31370 == UINT64_C(0b01))"),
            ("buffer", "Limit", "(zgaz31748 == UINT64_C(0b1))", "(zgaz31748 == UINT64_C(0b0))"),
            ("query", "Enabled", "not(zgaz31757)", "zgaz31757"),
            ("wrapper", "Level", "zPSTATE.zEL", "zEL3"),
        ]
    else:
        changes = [
            ("allow", "Access", "MDCR_EL3[SBRBE] == 0b00", "MDCR_EL3[SBRBE] == 0b01"),
            ("buffer", "Limit", "PMBLIMITR_EL1[E] == 0b1", "PMBLIMITR_EL1[E] == 0b0"),
            ("query", "Enabled", "not_bool(ProfilingBufferEnabled())", "ProfilingBufferEnabled()"),
            ("wrapper", "Level", "PSTATE.EL", "EL3"),
        ]
    edits = []
    for field, label, before, after in changes:
        original = parts[field]
        check(original.count(before.encode()) == 1, "ambiguous guard edit")
        raw = original.replace(before.encode(), after.encode())
        alt, _ = project(raw, field, c)
        diff, = [(i, b) for i, (a, b) in enumerate(zip(rows[field], alt, strict=True)) if a != b]
        edits.append([field, label, *diff, digest(raw)])
    return edits


def projections(archive, current, old_base, new_base):
    old, new = bodies(old_base, False), bodies(new_base, False)
    check(old == new and ranges(old_base) == ranges(new_base), "changed Sail gates")
    original = bodies(archive, True)
    latest = original if current == archive else bodies(current, True)
    verify(original, latest)
    source, first = table(new, False)
    target, second = table(latest, True)
    target = profile.match_target(table(original, True)[0], target, second, "buffer", 71)
    a, before = shifts(archive)
    b, after = (a, before) if archive == current else shifts(current)
    check(a == b, "different register field layout")
    for name, left in before.items():
        right = after[name]
        mapping = binding.census.correspond(left, right)
        check(binding.tokens(binding.rename(left, mapping)) == binding.tokens(right), "different field reader "+name)
    code = dict(sail=source, compiled=target, ranges=ranges(new_base), shifts=b,
                refusals=[controls(old, source, False), controls(original, target, True)])
    return dict(paths=code, source=first, target=second,
                accessors={name: [digest(raw), digest(after[name])] for name, raw in before.items()})


PIN = "6ee2b231c9f1b44b586336dbc07e666035a5c05d4490cd076667a43cf2d1f28c"


def qualify(archive, current, old_base, new_base):
    check(digest(archive) == binding.OLD, "wrong guard reference")
    check(digest(old_base) == profile.bp.PINS["old"][0] and digest(new_base) == profile.bp.PINS["new"][0],
          "wrong Arm guard sources")
    record = projections(archive, current, old_base, new_base)
    witness(record)
    return dict(archive=binding.OLD, current=digest(current), old=digest(old_base), new=digest(new_base), **record)


def render(program):
    return "⟨"+",\n".join("[\n  "+",\n  ".join(program[k])+"]" for k in FIELDS.values())+"⟩"


def layout(entries):
    return "⟨"+",".join("⟨"+str(a)+","+str(b)+"⟩" for a, b in entries)+"⟩"


def witness(record):
    paths = record["paths"]
    check(digest(profile.canonical(paths)) == PIN, "different guard projection")
    code = """import BranchProfileGuards
import BranchProfileCode
namespace NiuePay.BranchProfileGateCode
open BranchHelper BranchProfileGuards
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def sail : Paths := """+render(paths["sail"])+"""
def compiled : Paths := """+render(paths["compiled"])+"""
def ranges : Layout Range := """+layout(paths["ranges"])+"""
def shifts : Layout Shift := """+layout(paths["shifts"])+"""

theorem src : Checked sail := by decide +kernel
theorem tgt : Checked compiled := by decide +kernel
theorem fields : Matched ranges shifts := by decide +kernel

def baseline : Inputs := ⟨0,true,false,false,true,0,0x10000000,0,0x103604f⟩

theorem boot : observe Range.read ranges baseline = some true ∧
    observe Shift.read shifts baseline = some true := by decide +kernel

theorem gate (u v : Owner) :
    allowed sail = some false ∧ allowed compiled = some false ∧
    enabled sail u = some false ∧ enabled compiled v = some false :=
  ⟨src.1,tgt.1,disabled src u,disabled tgt v⟩

theorem paired (t b : Bool) (a c d e : Owner) :
    record sail BranchProfileCode.sail = record compiled BranchProfileCode.compiled ∧
    sample sail BranchProfileCode.sail t b a c = sample compiled BranchProfileCode.compiled t b d e := by
  obtain ⟨left,first⟩ := writes src BranchProfileCode.src t b a c
  obtain ⟨right,second⟩ := writes tgt BranchProfileCode.tgt t b d e
  exact ⟨left.trans right.symm,first.trans second.symm⟩

theorem caller (x : Inputs) {b : Bool} (profile : observe Range.read ranges x = some b)
    (a c d e : Owner) {m : Model} (valid : Valid m) (cfg : Config) (s : State)
    (r : Request) (known : BranchInterpreter.code r ≠ some 134) :
    observe Shift.read shifts x = some b ∧
    interpret sail BranchProfileCode.sail b a c BranchCode.sail m cfg s r =
      interpret compiled BranchProfileCode.compiled b d e BranchCode.generated m cfg s r := by
  rw [← observed fields,agree src BranchProfileCode.src b a c BranchCode.src valid cfg s r known,
      agree tgt BranchProfileCode.tgt b d e BranchCode.tgt valid cfg s r known]
  exact ⟨profile,rfl⟩

#print axioms src
#print axioms tgt
#print axioms fields
#print axioms boot
#print axioms gate
#print axioms paired
#print axioms caller
"""
    tests = {"allow": "allowed ALT", "buffer": "buffering ALT unused",
             "query": "query ALT false", "wrapper": "wrapper ALT false"}
    for side, base, edits in zip(("source", "target"), ("sail", "compiled"), paths["refusals"], strict=True):
        for field, label, index, replacement, _ in edits:
            key = side+label
            changed = f"{{{base} with {field} := {base}.{field}.set {index} ({replacement})}}"
            test = tests[field].replace("ALT", changed)
            code += f"\ntheorem {key} :\n    {test} ≠ some false := by decide +kernel\n#print axioms {key}\n"
    return code+"end NiuePay.BranchProfileGateCode\n"
