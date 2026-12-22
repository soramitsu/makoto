"""Explore the complete Sail and emitted C bodies of the remaining register calls.

The front end uses the original syntax readers. The explorer follows jumps
and returns, forks for *every* external value (including repeated reads),
and stops at the first failed assertion. Lean subsequently replays the
resulting trees on consistent physical register values. Unrecognized live
operations fail the projection. No source or C code is executed here.
"""
import re

if __package__:
    from . import translation_registers as registers
else:
    import translation_registers as registers

syntax, check = registers.decode_syntax, registers.check
PAIR = "ztuple_z8z5boolzCz0z5boolz9"
ROUTINES = {
    # Function, C result, arguments in Sail spelling.
    "ELUsingAArch32": ("bool", ["el"]),
    "ELStateUsingAArch32": ("bool", ["el", "secure"]),
    "ELStateUsingAArch32K": ("struct "+PAIR, ["el", "secure"]),
    "HaveAArch32EL": ("bool", ["el"]),
    "IsSecureBelowEL3": ("bool", []),
    "SecurityStateAtEL": ("enum zSecurityState", ["EL"]),
    "CurrentSecurityState": ("enum zSecurityState", []),
    "HaveRME": ("bool", []),
    "HaveSecureState": ("bool", []),
    "EffectiveSCR_EL3_NS": ("uint64_t", []),
    "Unreachable": ("unit", []),
}
ASSERTIONS = {
    "ELStateUsingAArch32": "assert(known);",
    "Unreachable": "assert(false)",
    "SecurityStateAtEL": "assert(EL != EL2 | EL2Enabled());",
}
FIELDS = (("SCR_EL3", "NSE", "nse"), ("SCR_EL3", "NS", "ns"), ("SCR", "NS", "legacy"))
TAGS = {"SS_Secure": "secure", "SS_NonSecure": "nonsecure", "SS_Realm": "realm", "SS_Root": "root"}
TYPES = {"unit", "bool", "uint64_t", "enum:zSecurityState", "struct:zSCRType", "struct:"+PAIR}
SLOTS = {"known", "aarch32", "aarch32_below_el3", "aarch32_at_el1", "effective_nse_ns"}


class Reader(syntax.Reader):
    def s_stmt(self):
        if self.peek() == "return" and self.peek(1) == "(" and self.peek(2) == "(" and self.peek(4) == ",":
            self.pos += 3
            pair = self.args(self.expr)
            check(len(pair) == 2, "unexpected Sail tuple return")
            self.take(")")
            return "return", ("pair", *pair)
        return super().s_stmt()

    def c_stmt(self):
        if self.peek() == "struct" and self.peek(1) == PAIR and self.peek(3) == "=":
            self.pos += 2
            name = self.ident()
            for word in "= { . ztup0 = false , . ztup1 = false } ;".split():
                self.take(word)
            return (("declare", name, "struct:"+PAIR),
                    ("assign", name, ("pair", ("var", "false"), ("var", "false")), False))
        return super().c_stmt()


def desugar(block):
    """Lower the Sail match to ordered equality tests on a bound local."""
    out = []
    for stmt in block:
        op, *args = stmt
        if op == "if":
            stmt = ("if", args[0], desugar(args[1]), desugar(args[2]))
        elif op == "match":
            value, cases = args
            check(value == ("var", "effective_nse_ns") and cases[-1][0] == "_", "unsupported match")
            chain = desugar(cases[-1][1])
            for pattern, body in reversed(cases[:-1]):
                check(re.fullmatch(r"0b[01]{2}", pattern), "bad security pattern")
                chain = (("if", ("==", value, ("lit", pattern)), desugar(body), chain),)
            out.extend(chain)
            continue
        out.append(stmt)
    return tuple(out)


def parse(key, text, c):
    result, names = ROUTINES[key]
    if c:
        types = {"el": "uint64_t", "secure": "bool", "EL": "uint64_t"}
        args = ", ".join(types[k]+" z"+k for k in names)
        header = re.escape(result+" z"+key+"(")
        header += re.escape(args) if names else r"unit (zgsz3[0-9]+)"
        match = re.match(header+r"\)\s*", text)
        check(match, "bad C signature for "+key)
        params = ["z"+k for k in names] if names else [match[1]]
        text = text[match.end():]
    else:
        params = names
        args = names[0] if len(names) == 1 else "("+", ".join(names)+")"
        if key == "HaveAArch32EL":
            header = "function HaveAArch32EL(el) = "
            check(text.startswith(header), "bad implementation clause")
            text = "{return("+text[len(header):]+")}"
        else:
            header = "function "+key+" "+args+" = "
            check(text.startswith(header), "bad Sail signature for "+key)
            text = text[len(header):]
    reader = Reader(text, c)
    reader.execution = False
    statements = reader.block()
    check(reader.peek() == "<end>", "trailing statements in "+key)
    code = syntax.flatten(desugar(statements))
    for j, stmt in enumerate(code):
        if stmt[0] in ("jump","test"):
            check(j < stmt[-1] <= len(code), "invalid control transfer in "+key)
        if stmt[0] == "declare":
            check(c and stmt[2] in TYPES, "unsupported C declaration "+str(stmt))
    return params, code


class Missing(Exception):
    """Re-run the entire routine with one additional observed response."""


class Halt(Exception):
    """An assertion in the actual program was reached with false."""


def boolean(x):
    check(type(x) is bool, "expected a Boolean")
    return x


def bit(x):
    check(type(x) is int and x in (0,1), "expected a bit")
    return x


def run(procs, c, locations, routine, args, responses, visited):
    prefix = "z" if c else ""
    unit = ("unit",) if c else ()
    constants = {prefix+"EL"+str(i):i for i in range(4)}
    constants.update({prefix+k:k for k in (*TAGS, "SCR", "SCR_EL3", "FEAT_RME")})
    constants.update({"UNIT":"unit", "true":True, "false":False, "undefined":None})
    used = 0

    def ask(code):
        nonlocal used
        if used == len(responses):
            raise Missing(code)
        name, val = responses[used]
        check(code == name, "unstable path")
        used += 1
        return val

    def invoke(key, values, depth):
        check(depth < 12, "unexpected recursion")
        params, code = procs[key]
        env = dict(zip(params, values, strict=True))
        types = {}

        def read(k):
            if k == ("zPSTATE.zEL" if c else "PSTATE.EL"):
                return ask("pstate")
            if k in constants:
                return constants[k]
            base, dot, field = k.partition(".")
            val = env.get(base)
            check(val is not None, "unknown or uninitialized local "+k)
            if dot:
                check(c and types.get(base) == "struct:"+PAIR and field in ("ztup0", "ztup1"),
                      "bad tuple projection "+k)
                return boolean(val[int(field[-1])])
            return val

        def write(k, v):
            base, dot, field = k.partition(".")
            check(base in (types if c else SLOTS), "nonlocal write "+k)
            if dot:
                check(c and types[base] == "struct:"+PAIR and field in ("ztup0", "ztup1"),
                      "bad tuple destination "+k)
                parts = list(env.get(base) or (None,None))
                parts[int(field[-1])] = boolean(v)
                v = tuple(parts)
            env[base] = v

        def field(reg, name):
            if name == "NS" and type(reg) is tuple and len(reg) == 2 and reg[0] == "generic":
                return bit(reg[1])
            for r, label, ident in FIELDS:
                if reg == r and name == label:
                    return ask(ident)
            raise ValueError("unknown field read "+str((reg,name)))

        def call(name, xs):
            if c and name == "UINT64_C":
                v, = xs
                check(type(v) is int, "invalid UInt64 literal")
                return v
            if name == ("not" if c else "not_bool"):
                b, = xs
                return not boolean(b)
            if name == ("sail_assert" if c else "assert"):
                check(key in ASSERTIONS and len(xs) == (2 if c else 1), "unexpected assertion")
                if c:
                    check(xs[1] == locations[key], "wrong assertion location in "+key)
                if not boolean(xs[0]):
                    check(key in ("Unreachable", "SecurityStateAtEL"), "mode known assertion failed")
                    raise Halt("invalidTag" if key == "Unreachable" else "disabled")
                return "unit"
            if c:
                if name == "z_get_SCRType_NS":
                    arg, = xs
                    check(type(arg) is tuple and arg[0] == "generic", "expected SCR_GEN_read")
                    return field(arg,"NS")
                for reg, label, _ in FIELDS:
                    if name == "z_get_"+reg+"_Type_"+label:
                        check(xs == (reg,), "wrong SCR getter operand")
                        return field(reg,label)
                check(name.startswith("z"), "unknown C operation "+name)
                name = name[1:]
            if name == "HaveEL" and xs in ((2,), (3,)):
                return True
            if name == "HaveSecureEL2Ext" and xs == unit:
                return ask("sel2")
            if name == "IsFeatureImplemented" and xs == ("FEAT_RME",):
                return ask("rme")
            if name == "SCR_GEN_read" and xs == unit:
                return "generic", ask("generic")
            if name == "EL2Enabled" and xs == unit:
                return ask("enabled")
            check(name in procs, "unsupported live call "+name)
            if not ROUTINES[name][1]:
                check(xs == unit, "wrong arguments to "+name)
            if name in ("ELUsingAArch32","ELStateUsingAArch32","ELStateUsingAArch32K","HaveAArch32EL"):
                check(xs[0] in (2,3), "mode query outside EL2 and EL3")
            return invoke(name, xs, depth+1)

        def expr(node):
            op, *a = node
            if op == "lit":
                return int(a[0], 0)
            if op == "string":
                return a[0][1:-1]
            if op == "var":
                return read(a[0])
            if op == "not":
                return not boolean(expr(a[0]))
            if op == "pair":
                return tuple(boolean(expr(v)) for v in a)
            if op == "call":
                return call(a[0], tuple(expr(x) for x in a[1]))
            if op == "if":
                return expr(a[1] if boolean(expr(a[0])) else a[2])
            if op == "slice":
                check(not c and a[1] == a[2] and a[1][0] == "var","bad Sail getter")
                return field(expr(a[0]), a[1][1])
            if not c and op in ("&","|"):
                left = boolean(expr(a[0]))
                if left == (op == "|"):
                    return left
                return boolean(expr(a[1]))
            if op in ("==","!="):
                x,y = expr(a[0]),expr(a[1])
                check(type(x) is type(y), "incompatible operands")
                return (x == y) == (op == "==")
            if not c and op == "@":
                return 2*bit(expr(a[0]))+bit(expr(a[1]))
            if c and op == "<<":
                check(a[1] == ("lit","1"), "unexpected shift")
                return bit(expr(a[0])) << 1
            if c and op == "|":
                x,y = expr(a[0]),bit(expr(a[1]))
                check(type(x) is int and x in (0,2), "wrong concatenation")
                return x | y
            raise ValueError("unsupported expression "+str(node))

        pc = 0
        while pc < len(code):
            visited[key].add(pc)
            op, *a = code[pc]
            pc += 1
            if op == "jump":
                pc = a[0]
            elif op == "test":
                if not boolean(expr(a[0])):
                    pc = a[1]
            elif op == "return":
                return expr(a[0])
            elif op == "declare":
                name, ty = a
                check(name not in env and name not in constants, "shadowed C local "+name)
                env[name] = None
                types[name] = ty
            elif op == "tuple":
                check(not c and not a[2], "unexpected binding scope")
                pair = expr(a[1])
                for k,v in zip(a[0],pair,strict=True):
                    write(k,boolean(v))
            elif op == "assign":
                write(a[0],expr(a[1]))
            elif op == "eval":
                if not c and a[0][:2] == ("call","return"):
                    value, = a[0][2]
                    return expr(value)
                check(expr(a[0]) == "unit", "unconsumed expression")
            else:
                raise ValueError("unsupported live statement "+op)
        check(not c and key == "Unreachable", "fell off end of "+key)
        return "unit"

    try:
        out = invoke(routine,args,0)
    except Halt as e:
        result = e.args[0]
    else:
        if routine == "ELUsingAArch32":
            result = "mode32" if boolean(out) else "mode64"
        else:
            check(out in TAGS, "invalid security value")
            result = TAGS[out]
    check(used == len(responses), "unused observation")
    return result


def program(parts, c, locations):
    procs = {key:parse(key,parts[key],c) for key in ROUTINES}
    visited = {k:set() for k in procs}
    nodes = 0

    def branch(entry, args, responses=()):
        nonlocal nodes
        nodes += 1
        check(nodes <= 2048 and len(responses) <= 24, "unsupported control tree")
        try:
            return run(procs, c, locations, entry, args, responses, visited)
        except Missing as e:
            name, = e.args
        values = {"pstate":range(4), "sel2":(False,True), "enabled":(False,True),
                  "rme":(False,True)}.get(name,(0,1))
        return [name,*(branch(entry,args,responses+((name,v),)) for v in values)]

    result = {"el2":branch("ELUsingAArch32",(2,)), "el3":branch("ELUsingAArch32",(3,)),
              "current":branch("CurrentSecurityState",("unit",) if c else ())}
    coverage = {k:[len(visited[k]),len(ops)] for k,(_,ops) in procs.items()}
    check(all(count for count,_ in coverage.values()), "unvisited routine")
    return result, coverage


def expression(code, depth=0):
    check(depth <= 24, "tree too deep")
    if isinstance(code, str):
        check(code in {*TAGS.values(), "mode64", "mode32", "disabled", "invalidTag"}, "bad leaf")
        return "(.done ."+code+")"
    check(type(code) is list and code, "empty tree")
    name, *args = code
    if name == "pstate":
        check(len(args) == 4, "need four levels")
        op = ".level"
    else:
        check(len(args) == 2 and name in {"enabled","generic","rme","sel2","ns","nse","legacy"}, "bad test")
        op = ".test ."+name
    return "("+op+" "+" ".join(expression(child,depth+1) for child in args)+")"


def literal(p):
    layout = p["layout"]
    check(layout.keys() == {"nse","ns","legacy","rme"} and
          p.keys() == {"el2","el3","current","layout"}, "bad security schema")
    fields = []
    for k in ("nse","ns","legacy"):
        lo, width = layout[k]
        check(type(lo) is int and type(width) is int and
              0 <= lo < lo+width <= (32 if k == "legacy" else 64), "bad field")
        fields.append(f"⟨{lo},{width}⟩")
    check(type(layout["rme"]) is int and 0 <= layout["rme"] < 258, "bad feature")
    fields.append(str(layout["rme"]))
    return "⟨⟨"+",".join(fields)+"⟩,\n  "+",\n  ".join(expression(p[k]) for k in ("el2","el3","current"))+"⟩"


def witness(data):
    return """import ArmSecurityFlow
namespace NiuePay.ArmSecurity
open AddressFlow AddressInstances

set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 32768

def sail : Inputs := """+literal(data["sail"])+"""
def generated : Inputs := """+literal(data["generated"])+"""

theorem fromSail : Valid sail := by decide +kernel
theorem fromC : Valid generated := by decide +kernel
theorem feature :
    RegisterTables.sailFeatures.idxOf "FEAT_RME" = sail.layout.rme.val ∧
    RegisterTables.cFeatures.idxOf "FEAT_RME" = generated.layout.rme.val := by decide +kernel

theorem wrongNSE : ¬ Valid {generated with layout := { generated.layout with nse := ⟨61,1⟩ }} :=
  by decide +kernel
theorem missingRead : ¬ Valid {sail with el2 := .done .mode64} := by decide +kernel
theorem wrongState : ¬ Valid {generated with current := .done .secure} := by decide +kernel

variable {α : Type}

theorem values (s : Machine) :
    view false sail s = (if fault s = none then some (direct s) else none) ∧
    view true generated s = (if fault s = none then some (direct s) else none) :=
  ⟨readback fromSail false s,readback fromC true s⟩

theorem monitored (s : Machine) (read : α → Fetch → Option α)
    (f : α → Event → Option α) (x : α) (a : Query) :
    start false sail s read f x a = start true generated s read f x a :=
  paired fromSail fromC s read f x a

/-- No callback or validity hypotheses on the physical reads. -/
theorem closed (s : Machine) (f : α → Event → Option α) (x : α) (a : Query) :
    start false sail s silent f x a = start true generated s silent f x a ∧
    start true generated s silent f x a =
      (if fault s = none then play f x snapshot a else none) :=
  ⟨monitored s silent f x a,agreement fromC s f x a⟩

/-- With the non-register events left visible, specialize the wrapper
to the same FEAT_RME bit used by the security logic. -/
theorem physicalRun (s : Machine) (f : α → Event → Option α) (x : α) (a : Scenario) :
    start false sail s silent f x (query s a) = start true generated s silent f x (query s a) ∧
    start true generated s silent f x (query s a) =
      (if fault s = none then play f x snapshot (query s a) else none) :=
  closed s f x (query s a)

def result (s : Machine) : Option Unit := if fault s = none then some () else none

/-- With the other events recorded as successes too, the sole source
of a missing result is a security assertion at requested EL0. -/
theorem outcome (s : Machine) (a : Scenario) :
    start false sail s silent silent () (query s a) = result s ∧
    start true generated s silent silent () (query s a) = result s := by
  obtain ⟨same,target⟩ := physicalRun s silent () a
  have old : play silent () snapshot (query s a) = some () := by
    rw [play,complete snapshotOk]
    exact idleFold _ _
  rw [same,target,old]
  exact ⟨rfl,rfl⟩

def exampleState (level : Fin 4) (rme sel2 : Bool) : Machine :=
  ⟨fun slot => if slot = .scr64 then 0x4000000000000000 else 0,
    fun i => if i = 232 then rme else if i = 117 then sel2 else false,0,level,0⟩

theorem negative :
    fault (exampleState 2 false false) = some .disabled ∧
    fault (exampleState 1 true true) = some .invalidTag := by decide +kernel

theorem positive :
    fault {exampleState 1 true true with requestedEL := 1} = none ∧
    fault (exampleState 1 true false) = none ∧
    (determined (exampleState 1 true false)).current.answer = .realm ∧
    (determined (exampleState 3 true true)).current.answer = .root := by decide +kernel

theorem counterexample (a : Query) :
    start true generated (exampleState 1 true true) silent silent () a = none ∧
    play silent () snapshot a = some () := by
  rw [(closed _ _ _ _).2,negative.2,play,complete snapshotOk]
  exact ⟨rfl,idleFold _ _⟩

#print axioms fromSail
#print axioms fromC
#print axioms feature
#print axioms wrongNSE
#print axioms missingRead
#print axioms wrongState
#print axioms values
#print axioms monitored
#print axioms closed
#print axioms physicalRun
#print axioms outcome
#print axioms negative
#print axioms positive
#print axioms counterexample
end NiuePay.ArmSecurity
"""


CALLER = "AArch64_TranslateAddress"
PARENTS = {
    "TranslationRegime": ["EL3", "security", "EL3"],
    "TTBR0_read": ["EL3","security"], "TTBR1_read": ["EL3","security"],
    "IsSecureEL2Enabled": ["EL3"], "VMID_read": ["EL2"], "ELIsInHost": ["EL2"],
}
PRIOR = ("HaveEL","HaveSecureEL2Ext","EL2Enabled","HaveAArch64","SCR_GEN_read","IsFeatureImplemented")
GETTERS = tuple("z_get_"+reg+"_Type_"+name for reg,name,_ in FIELDS)
SIGNATURE = {
    "ELUsingAArch32":"bits(2) -> bool",
    "ELStateUsingAArch32":"forall ('secure : Bool).\n  (bits(2), bool('secure)) -> bool",
    "ELStateUsingAArch32K":"forall ('secure : Bool).\n  (bits(2), bool('secure)) -> (bool, bool)",
    "HaveAArch32EL":"bits(2) -> bool", "IsSecureBelowEL3":"unit -> bool",
    "SecurityStateAtEL":"bits(2) -> SecurityState", "CurrentSecurityState":"unit -> SecurityState",
    "HaveRME":"unit -> bool","HaveSecureState":"unit -> bool","EffectiveSCR_EL3_NS":"unit -> bits(1)",
    "Unreachable":"unit -> unit",
}


def extract(base, impl, model):
    """Every selected routine is anchored at its signature and extends through
    the final top-level brace. The model and all source files are pinned."""
    exact = registers.exact
    spans = registers.census.index(model)
    src, code = {}, {}
    for name in (*ROUTINES,*PARENTS,*PRIOR,CALLER):
        src[name] = (exact(impl,"function "+name+".+") if name in ("HaveAArch32EL","HaveEL")
                     else exact(base,r"function "+name+r" [\s\S]*?^\}"))
        code[name] = model[spans["z"+name]].decode()
    for key, signature in SIGNATURE.items():
        src["val "+key] = exact(base, re.escape("val "+key+" : "+signature))
    for reg in ("SCR_EL3","SCR"):
        src[reg] = exact(base,r"bitfield "+reg+r"_Type\s*:[^{}]+\{[^{}]+\}")
    for getter in GETTERS:
        code[getter] = model[spans[getter]].decode()
    head = model[:spans["z"+CALLER].start].decode()
    for key in ("ProcState","AccessDescriptor"):
        src[key] = exact(base,r"struct "+key+r" = \{[^{}]+\}")
        code[key] = exact(head,r"struct z"+key+r" \{[^{}]+\};")
    src["PSTATE"] = exact(base,"register PSTATE : ProcState")
    code["PSTATE"] = exact(head,"struct zProcState zPSTATE;")
    code[PAIR] = exact(head,r"struct "+PAIR+r" \{[^{}]+\};")
    loc = {}
    for name, value in ASSERTIONS.items():
        raw = src[name]
        lines = [(line,t) for line,t in enumerate(raw.splitlines()) if t.strip()==value]
        check(len(lines)==1,"wrong assertion source in "+name)
        line, t = lines[0]
        y = base.count("\n",0,base.index(raw))+1+line
        x = t.rindex(")")
        loc[name] = f"src/v8_base.sail:{y}.{x}-{y}.{x+1}"
        check(code[name].count("sail_assert(") == code[name].count('"'+loc[name]+'"') == 1,
              "wrong assertion site in "+name)
    return src,code,loc


def decls(src, code):
    """Verify the exact field map, allowing the generated sort by name."""
    count = {}
    for key in ("ProcState","AccessDescriptor"):
        fields = {}
        for item in src[key].split("{")[1].split("}")[0].split(","):
            k,sep,v = item.strip().partition(" : ")
            check(sep and re.fullmatch(r"\w+",k) and k not in fields, "bad source declaration")
            fields[k] = v
        def ctype(v):
            if re.fullmatch(r"bits\([1-8]\)",v):
                return "uint64_t"
            if v == "bool":
                return v
            check(key == "AccessDescriptor" and v in
                  ("MPAMinfo","SecurityState","AccessType","MemAtomicOp","CacheOp",
                   "CacheType","CacheOpScope","VARange"), "bad access type")
            return ("struct z" if v == "MPAMinfo" else "enum z")+v
        body = " ".join(ctype(fields[k])+" z"+k+";" for k in sorted(fields))
        registers.recognize("struct z"+key+" { "+body+" };",code[key],True)
        if key == "ProcState":
            check(fields["EL"] == "bits(2)","bad PSTATE.EL")
        else:
            check(fields["el"] == "bits(2)" and fields["ss"] == "SecurityState","bad descriptor")
        count[key] = len(fields)
    registers.recognize("struct "+PAIR+" { bool ztup0; bool ztup1; };",code[PAIR],True)
    check(src["PSTATE"]=="register PSTATE : ProcState" and code["PSTATE"]=="struct zProcState zPSTATE;",
          "wrong physical register")
    check(src[CALLER].count("let regime : Regime = TranslationRegime(accdesc.el);")==1 and
          src[CALLER].count("AArch64_GetTranslationStartInfo(regime, accdesc.ss, accdesc, va, size);")==1,
          "changed Sail caller")
    wire = (r"uint64_t (zgaz3[0-9]+);\s*\1 = zaccdesc\.zel;\s*zregime = zTranslationRegime\(\1\);\s*\}"
            r"\s*RECREATE\(zTranslationStartInfo\)\(&(zghz3[0-9]+)\);\s*\{\s*"
            r"enum zSecurityState (zgaz3[0-9]+);\s*\3 = zaccdesc\.zss;\s*"
            r"zAArch64_GetTranslationStartInfo\(&\2, zregime, \3, zaccdesc, zva, zsizze\);")
    check(len(re.findall(wire,code[CALLER]))==1,"wrong C caller sources")
    return count


def link(src, code, previous):
    reg = previous["registers"]
    registers.linked(reg,previous["context"])
    old,new = registers.hashes(src),registers.hashes(code)
    for k in (*PRIOR,*PARENTS):
        expect = (previous["context"]["bodies"][k] if k == "TranslationRegime" else
                  [reg["source_sha256"][k],reg["generated_sha256"]["z"+k]])
        check(expect == [old[k],new[k]],"different binding for "+k)
    for k in ("SCR","SCR_EL3"):
        check(reg["source_sha256"][k+"_Type"]==old[k],"different Sail field declaration")
    for key, wanted in PARENTS.items():
        for c, body in ((False,src[key]),(True,code[key])):
            z, unit = ("z","UNIT") if c else ("","")
            calls = re.findall(r"\b"+z+r"(ELUsingAArch32|CurrentSecurityState)\(([^()]*)\)",body)
            tags = []
            for name, arg in calls:
                if name == "ELUsingAArch32":
                    check(arg in (z+"EL2",z+"EL3"),"invalid mode argument")
                    tags.append(arg.removeprefix(z))
                else:
                    check(arg==unit,"invalid security call")
                    tags.append("security")
            check(tags==wanted,"changed sites in "+key)
    return PARENTS


def layout(parts, c, names):
    out = {}
    for i,(reg,field,key) in enumerate(FIELDS):
        if c:
            template = registers.GETTER.replace("X_",reg+"_").replace("FIELD",field).replace("BODY",registers.SMALL)
            values = registers.recognize(template,parts[GETTERS[i]],True)
            out[key] = [values["nLow"],values["nWidth"]]
        else:
            out[key] = registers.bitfields(parts[reg],reg)[field]
    check(names.count("FEAT_RME")==1,"ambiguous RME")
    out["rme"] = names.index("FEAT_RME")
    return out


def project(src, code, loc, previous):
    count = decls(src,code)
    sites = link(src,code,previous)
    coverage, data = {}, {}
    for k,parts,c in (("sail",src,False),("generated",code,True)):
        data[k],coverage[k] = program(parts,c,loc)
        data[k]["layout"] = layout(parts,c,previous["registers"][k]["enumeration"])
        literal(data[k])
    check(data["sail"] == data["generated"],"security trees or layouts disagree")
    return dict(**data,coverage=coverage,sites=sites,fields=count,locations=loc,
                source_sha256=registers.hashes(src),generated_sha256=registers.hashes(code))
