"""Project the disabled BRBEBranch and SPEBranch paths from paired Arm models.

The reader retains both sides' guard order, argument forwarding, state writes
and early exits. It replaces whole active-profile regions with stopping
instructions. BranchProfile.lean checks execution of the emitted statements.
"""
import json

if __package__:
    from . import branch_project as bp, decode_syntax as syntax, regenerated_binding as binding
else:
    import branch_project as bp
    import decode_syntax as syntax
    import regenerated_binding as binding

check = binding.check
digest = binding.digest
SIGNATURES = {
    "BRBEBranch": ("br_type, cond, target_address", "enum zBranchType zbr_type, bool zcond, uint64_t ztarget_address"),
    "SPEBranch": ("target, branch_type, conditional, taken_flag",
                  "lbits ztarget, enum zBranchType zbranch_type, bool zconditional, bool ztaken_flag"),
    "SPEBranch__1": ("target, branch_type, conditional, taken_flag, is_isb",
                     "lbits ztarget, enum zBranchType zbranch_type, bool zconditional, bool ztaken_flag, bool zis_isb"),
}
FIELDS = dict(zip(SIGNATURES, ("record", "wrapper", "sample"), strict=True))
LAST = "__last_branch_valid"
PREVIOUS = "SPESamplePreviousBranchAddressValid"
OPS = {
    "BranchRecordAllowed": "allowed", "FilterBranchRecord": "filter",
    "StatisticalProfilingEnabled": "enabled", "SPEBranch__1": "next",
    "IsZero": "isZero", "not_bool": "neg", "not": "neg",
    "_get_PMSIDR_EL1_Type_PBT": "pbt", "RECREATE:lbits": "recreate",
    "CONVERT_OF:lbits:fbits": "convert",
}
VALUES = {
    "PSTATE.EL": ".el", "PSTATE.zEL": ".el", "UNIT": ".unit",
    "BranchType_ERET": ".eret", "BranchType_EXCEPTION": ".exception",
    "undefined": ".unknown", "PMSIDR_EL1": ".pms",
    "false": "(.bit false)", "true": "(.bit true)",
}


class Reader(syntax.Reader):
    def s_stmt(self):
        # Indexed writes in the active path have nested subscripts. Parse
        # them fully before identifying the boundaries of the stopped block.
        if self.peek() != "if" and self.peek(1) == "[":
            target = self.expr()
            while self.eat("["):
                hi = self.expr()
                lo = self.expr() if self.eat("..") else hi
                self.take("]")
                target = ("slice", target, hi, lo)
            self.take("=")
            return "replace", target, self.expr()
        return super().s_stmt()


def head(name, c):
    args = SIGNATURES[name][int(c)]
    return "unit z"+name+"("+args+")\n" if c else "function "+name+" ("+args+") = "


def bodies(raw, c):
    output = {}
    for name in SIGNATURES:
        start = b"\n"+head(name, c).encode()+b"{"
        check(raw.count(start) == 1, "missing or duplicated signature "+name)
        i = raw.index(start)+1
        text = raw[i:raw.index(b"\n}", i)+2]
        output[name] = text
    return output


def program(raw, name, c):
    h = head(name, c)
    text = raw.decode()
    check(text.startswith(h), "wrong profile signature")
    parser = Reader(text[len(h):], c)
    parser.execution = False
    block = list(parser.block())
    check(parser.peek() == "<end>", "trailing profile input")
    if not c and name == "SPEBranch__1":
        # Only an enum and simple constructor arms. Keep the wildcard arm.
        (i,) = [i for i, row in enumerate(block) if row[0] == "match"]
        _, value, arms = block[i]
        check([key for key, _ in arms] == ["BranchType_EXCEPTION", "BranchType_ERET", "_"],
              "unexpected branch selection")
        rest = arms[-1][1]
        for key, body in reversed(arms[:-1]):
            rest = (("if", ("==", value, ("var", key)), body, rest),)
        block[i:i+1] = rest
    return syntax.flatten(block)


def enclosing(code, index):
    # A structured test's false successor follows its true arm's forward
    # jump. Use the nearest such arm, independently of temporary names.
    return [(i, row[2]) for i, row in enumerate(code)
            if row[0] == "test" and i < index < row[2]-1 and code[row[2]-1][0] == "jump"]


def stopped(code, name, c):
    z = "z" if c else ""
    if name == "BRBEBranch":
        calls = [i for i, row in enumerate(code)
                 if row[0] in ("assign", "eval") and
                 row[2 if row[0] == "assign" else 1][:2] == ("call", z+"UpdateBranchRecordBuffer")]
        (invoked,) = calls
        ((test, end),) = enclosing(code, invoked)
        return [(test+1, end)]
    if name == "SPEBranch__1":
        first, second = [i for i, row in enumerate(code) if row[:2] == ("assign", z+PREVIOUS)]
        ((test, end),) = enclosing(code, first)
        (_, tail), _ = enclosing(code, second)
        ret = len(code)
        if c:
            ret, fallback = [i for i, row in enumerate(code) if row[0] == "return"]
            check(ret+1 == fallback == len(code)-1, "different helper exit")
        check(end <= second < tail < ret, "misordered profile blocks")
        return [(test+1, end), (tail, ret)]
    return []


def compact(code, ranges):
    """Stop on every jump into a cut region, even one into its middle."""
    rows, pc = [], {}
    for i, row in enumerate(code):
        cut = next((k for k, end in ranges if k <= i < end), None)
        if cut is not None and cut < i:
            pc[i] = pc[cut]
        else:
            pc[i] = len(rows)
            rows.append(("stop",) if cut is not None else row)
    pc[len(code)] = len(rows)
    for i, row in enumerate(rows):
        if row[0] in ("jump", "test"):
            skip = pc[row[-1]]-i-1
            check(skip >= 0, "backward profile edge")
            rows[i] = (*row[:-1], skip)
    return rows


class Lower:
    def __init__(self, name, c):
        self.c = c
        self.name = name
        args = SIGNATURES[name][int(c)].split(", ")
        self.env = {v.split()[-1]: i for i, v in enumerate(args)}
        self.slot = len(args)

    def short(self, token):
        return token.removeprefix("z") if self.c else token

    def define(self, token):
        check(token not in self.env or (not self.c and token == "collect_prev_br"), "redeclaration")
        i = self.slot
        self.env[token] = i
        self.slot += 1
        return i

    def destination(self, token, let):
        key = self.short(token)
        if key in (LAST, PREVIOUS):
            check(not let and token not in self.env, "shadowed validity bit")
            return ".last" if key == LAST else ".previous"
        if not self.c and (let or token not in self.env):
            self.define(token)
        check(token in self.env, "write outside frame "+token)
        return "(.slot "+str(self.env[token])+")"

    def expr(self, node):
        op, *vs = node
        if op == "var":
            variable, = vs
            if variable in self.env:
                return ".get "+str(self.env[variable])
            key = self.short(variable)
            check(key in VALUES, "unknown branch input "+variable)
            return ".lit "+VALUES[key]
        if op == "ref":
            variable, = vs
            check(self.c and binding.SLOT.fullmatch(variable.encode()), "unbound scratch")
            if variable not in self.env:
                self.define(variable)
            return ".lit (.ref "+str(self.env[variable])+")"
        if op in ("&", "|"):
            return (".both" if op == "&" else ".either")+"".join(" ("+self.expr(v)+")" for v in vs)
        if op in ("==", "!="):
            return ".op ."+("eq" if op == "==" else "ne")+" ["+",".join(map(self.expr, vs))+"]"
        if node == ("slice", ("var", "PMSIDR_EL1"), ("var", "PBT"), ("var", "PBT")):
            return ".op .pbt [.lit .pms]"
        check(op == "call", "unknown profile expression "+op)
        name, args = vs
        key = self.short(name)
        if name == "__IMPDEF_boolean":
            check(not self.c and len(args) == 1 and args[0][0] == "string", "unexpected implementation query")
            return ".lit .unknown"
        if name == "UINT64_C":
            check(args == (("lit", "1"),), "unsupported conversion width")
            return ".lit .one"
        check(key in OPS, "unknown profile operation "+key)
        return ".op ."+OPS[key]+" ["+",".join(map(self.expr, args))+"]"

    def emit(self, row):
        match row:
            case ("stop",) | ("eval", ("call", "sail_match_failure", _)):
                return ".stop"
            case ("declare", token, ty):
                check(ty in ("bool", "uint64_t", "unit"), "unexpected local type")
                return ".decl "+str(self.define(token))
            case ("assign", token, value, let):
                expr = self.expr(value)
                return ".put "+self.destination(token, let)+" ("+expr+")"
            case ("eval", ("call", "return", ())):
                return ".done (.lit .unit)"
            case ("eval", value):
                if not self.c and self.name == "SPEBranch":
                    return ".done ("+self.expr(value)+")"
                return ".put .discard ("+self.expr(value)+")"
            case ("return", value):
                return ".done ("+self.expr(value)+")"
            case ("test", cond, k):
                return ".test ("+self.expr(cond)+") "+str(k)
            case ("jump", k):
                return ".jump "+str(k)
        raise ValueError("unexpected profile instruction "+repr(row))


def project(raw, name, c):
    code = program(raw, name, c)
    cuts = stopped(code, name, c)
    rows = compact(code, cuts)
    lower = Lower(name, c)
    text = [lower.emit(row) for row in rows]
    return text, dict(raw=digest(raw), statements=len(code), stops=cuts, emitted=len(text))

def table(parts, c):
    programs, info = {}, {}
    for name in SIGNATURES:
        programs[FIELDS[name]], info[name] = project(parts[name], name, c)
    return programs, info


def controls(parts, data, c):
    """Reparse source changes. Each must change one projected instruction."""
    if c:
        changes = [
            ("Last", "record", b"z__last_branch_valid = zbranch_valid", b"z__last_branch_valid = true"),
            ("Filter", "record", b"if (zbranch_valid)", b"if (not(zbranch_valid))"),
            ("Args", "wrapper", b"zconditional, ztaken_flag, zis_isb", b"ztaken_flag, zconditional, zis_isb"),
            ("Isb", "wrapper", b"zis_isb = false", b"zis_isb = true"),
            ("Taken", "sample", b"if (ztaken_flag) {\n          zSPESamplePreviousBranchAddressValid",
             b"if (not(ztaken_flag)) {\n          zSPESamplePreviousBranchAddressValid"),
            ("Previous", "sample", b"zSPESamplePreviousBranchAddressValid = false",
             b"zSPESamplePreviousBranchAddressValid = true"),
            ("Probe", "sample", b" = not(zgaz31772);", b" = zgaz31772;"),
            ("Exit", "sample", b" = not(zgaz31786);", b" = zgaz31786;"),
        ]
    else:
        changes = [
            ("Last", "record", b"__last_branch_valid = branch_valid", b"__last_branch_valid = true"),
            ("Filter", "record", b"if branch_valid &", b"if not_bool(branch_valid) &"),
            ("Args", "wrapper", b"conditional, taken_flag, is_isb", b"taken_flag, conditional, is_isb"),
            ("Isb", "wrapper", b"is_isb : bool = false", b"is_isb : bool = true"),
            ("Taken", "sample", b"if taken_flag then {\n            SPESamplePreviousBranchAddressValid",
             b"if not_bool(taken_flag) then {\n            SPESamplePreviousBranchAddressValid"),
            ("Previous", "sample", b"SPESamplePreviousBranchAddressValid = false",
             b"SPESamplePreviousBranchAddressValid = true"),
            ("Probe", "sample", b"not_bool(IsZero(PMSIDR_EL1[PBT]))", b"IsZero(PMSIDR_EL1[PBT])"),
            ("Exit", "sample", b"if not_bool(StatisticalProfilingEnabled())", b"if StatisticalProfilingEnabled()"),
        ]
    result = []
    for suffix, field, orig, replacement in changes:
        name, = [name for name, kind in FIELDS.items() if kind == field]
        raw = parts[name]
        check(raw.count(orig) == 1, "ambiguous profile control "+suffix)
        mutated = raw.replace(orig, replacement)
        alternate, _ = project(mutated, name, c)
        diff, = [(i, b) for i, (a, b) in enumerate(zip(data[field], alternate, strict=True)) if a != b]
        result.append([suffix, field, *diff, digest(mutated)])
    return result


def match_target(reference, current, rows, name, pc):
    """Use one canonical program for the paired Lean reduction.

    The new compiler may have dropped the failure call after a final
    unconditional forward jump. Check the emitted code on both sides,
    including the displacement of every edge crossing the removed stop.
    """
    if reference == current:
        return reference
    key = FIELDS.get(name, name)
    before = reference[key]
    check(0 < pc < len(before) and before[pc] == ".stop" and before[pc-1].startswith(".jump "),
          "failure can be reached by fall-through")
    projected = []
    for i, instr in enumerate(before):
        if i == pc:
            continue
        if instr.startswith((".test ", ".jump ")):
            op, skip = instr.rsplit(" ", 1)
            dest = i+1+int(skip)
            check(dest != pc and i < dest <= len(before), "edge to omitted failure")
            instr = op+" "+str(int(skip)-int(i < pc < dest))
        projected.append(instr)
    check(reference | {key: projected} == current, "different projected helper bodies")
    rows[name]["removed_unreachable_stop"] = pc
    return reference


def projections(before, after, archive, current):
    old, new = bodies(before, False), bodies(after, False)
    check(old == new, "changed Sail helpers")
    reference = bodies(archive, True)
    candidate = reference if current == archive else bodies(current, True)
    for name in SIGNATURES:
        binding.correspond("z"+name, reference[name], candidate[name])
    source, first = table(new, False)
    target, second = table(candidate, True)
    target = match_target(table(reference, True)[0], target, second, "SPEBranch__1", 34)
    return dict(sail=source, compiled=target, source=first, target=second,
                refusals=[controls(new, source, False), controls(reference, target, True)])


def canonical(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"))+"\n").encode()


PIN = "6093a2b5a542d524c176063013dcb42ff94f8ad5d442e13d981a4ab056a7a9a5"


def qualify(archive, current, old_base, new_base, binding_report=None):
    """Reuse the caller's full binding ledger, or recompute it from the files."""
    check(digest(archive) == binding.OLD, "wrong C reference")
    check(digest(old_base) == bp.PINS["old"][0] and digest(new_base) == bp.PINS["new"][0],
          "wrong Arm model source")
    if binding_report is None:
        binding_report = binding.qualify(archive, current)
    latest = digest(current)
    check(binding_report["archive"] == binding.OLD and binding_report["current"] == latest,
          "wrong binding ledger")
    paths = projections(old_base, new_base, archive, current)
    for name in SIGNATURES:
        info = binding_report["definitions"]["z"+name]
        check(info["current"] == paths["target"][name]["raw"], "changed C body "+name)
    result = dict(archive=binding.OLD, current=latest, old=digest(old_base), new=digest(new_base), **paths)
    witness(result)
    return result


def render(prog):
    rows = [prog[key] for key in FIELDS.values()]
    return "⟨"+",\n".join("[\n  "+",\n  ".join(code)+"]" for code in rows)+"⟩"


def witness(record):
    # Seal every generated path and all edits. The full C digest and the
    # individual body digests depend on which translation is being checked.
    selected = {name: record[name] for name in ("sail", "compiled", "refusals")}
    check(digest(canonical(selected)) == PIN, "different profile paths")
    code = """import BranchProfile
namespace NiuePay.BranchProfileCode
open BranchProfile BranchHelper
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def sail : Paths := """+render(record["sail"])+"""
def compiled : Paths := """+render(record["compiled"])+"""

theorem src : Checked sail := by decide +kernel
theorem tgt : Checked compiled := by decide +kernel

theorem paired (a t b x y : Bool) :
    record sail a = record compiled a ∧ wrapper sail t = wrapper compiled t ∧
    sample sail t b x y = sample compiled t b x y ∧ through sail t b x y = through compiled t b x y :=
  correspondence src tgt a t b x y

theorem caller {m : Model} (valid : Valid m) (cfg : Config) (s : State) (r : Request)
    (known : BranchInterpreter.code r ≠ some 134) (b c : Bool) :
    interpret sail b BranchCode.sail m cfg s r = interpret compiled c BranchCode.generated m cfg s r := by
  rw [agree src BranchCode.src valid cfg s r known,agree tgt BranchCode.tgt valid cfg s r known]

theorem cross {m n : Model} (left : Valid m) (right : Valid n) (cfg : Config)
    {s t : State} (same : Visible s t) {r : Request} (ordinary : Normal r)
    (known : BranchInterpreter.code r ≠ some 134) (b c : Bool) :
    ∃ u v, interpret sail b BranchCode.sail m cfg s r = some u ∧
      interpret compiled c BranchCode.generated n cfg t r = some v ∧
      Visible u.state v.state ∧ u.announced = v.announced := by
  simp only [agree src BranchCode.src left cfg s r known,agree tgt BranchCode.tgt right cfg t r known]
  exact project left right cfg same ordinary

#print axioms src
#print axioms tgt
#print axioms paired
#print axioms caller
#print axioms cross
"""
    for side, base, edits in zip(("source", "target"), ("sail", "compiled"), record["refusals"], strict=True):
        for label, field, index, replacement, _ in edits:
            key = side+label
            changed = f"{{{base} with {field} := {base}.{field}.set {index} ({replacement})}}"
            test = {"record": "record ALT false ≠ some [.allowed false,.last false]",
                    "wrapper": "wrapper ALT true ≠ some [.forward true]",
                    "sample": "sample ALT true true false false ≠ some (history true true)"}[field]
            code += f"\ntheorem {key} :\n    {test.replace('ALT', changed)} := by decide +kernel\n#print axioms {key}\n"
    return code+"end NiuePay.BranchProfileCode\n"
