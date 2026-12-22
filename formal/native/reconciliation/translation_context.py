"""Execute the regime selector and five TLB builders with symbolic field origins.

All register reads, bitfield getters and bit operations are leaves. The
only admitted writes are local rebindings, checked scratch cells and
fresh output records. Missing fields retain their unspecified inputs.
"""
from hashlib import sha256
from itertools import product
import re

if __package__:
    from . import decode_syntax as syntax, regenerated_census as census
else:
    import decode_syntax as syntax
    import regenerated_census as census

check = census.check
SELECT = "TranslationRegime"
INFO = "AArch64_GetTranslationStartInfo"
CONTEXT = "AArch64_GetS1TLBContext"
LEAF = "AArch64_TLBContextEL"
LEVELS = ("3","2","20","10")
NAMES = (SELECT,CONTEXT,*(LEAF+i for i in LEVELS),INFO)
REGIMES = ("el3","el2","el20","el10","el30")
FIELDS = ("ss","regime","vmid","asid","va","cnp","accdesc","size")
GET = r"(TCR_EL[12]|TTBR[01]_EL[123])"
SLOT = r"zghz3[0-9]+"


class Reader(syntax.Reader):
    def s_stmt(self):
        if self.peek() == "tlbcontext" and self.peek(1) == ".":
            dst = self.expr()
            self.take("=")
            val = self.expr()
            if dst[0] == "slice":
                return ("replace", dst, val)
            check(dst[0] == "var", "bad field update")
            return ("assign",dst[1],val,False)
        if self.peek() == "let" and self.peek(1) == "tsi":
            for t in "let tsi : TranslationStartInfo = struct {".split():
                self.take(t)

            def field():
                key = self.ident()
                self.take("=")
                return key, self.expr()
            return ("struct",self.args(field,"}"))
        return super().s_stmt()


def parse(name, text, c):
    out = None
    if c:
        if name == SELECT:
            prefix = r"enum zRegime zTranslationRegime\(uint64_t zel\)"
        else:
            result = "TranslationStartInfo" if name == INFO else "TLBContext"
            prefix = r"void z"+name+r"\(struct z"+result+r" \*(zcbz3[0-9]+), "
            if name in (CONTEXT,INFO):
                prefix += "enum zRegime zregime, "
            prefix += "enum zSecurityState zss, "
            if name == INFO:
                prefix += r"struct zAccessDescriptor zaccdesc, uint64_t zva, sail_int zsizze\)"
            else:
                prefix += r"uint64_t zva, enum zTGx ztg\)"
        found = re.match(prefix+r"\n",text)
        check(found,"bad generated header "+name)
        text = text[found.end():]
        if name != SELECT:
            out = found[1]
            text = text.replace("(*(&"+out+"))", "&"+out)
        if name == INFO:
            pattern = r"COPY\(sail_int\)\(&\(\(&("+SLOT+r")\)->zsizze\), zsizze\);"
            text, count = re.subn(pattern,r"\1.zsizze = zsizze;",text)
            check(count == 1,"missing size copy")
    else:
        header = {SELECT:"el", CONTEXT:"(regime, ss, va, tg)", INFO:"(regime, ss, accdesc, va, size)"}
        expected = "function "+name+" "+header.get(name,"(ss, va, tg)")+" = "
        check(text.startswith(expected), "bad Sail header")
        text = text[len(expected):].replace("undefined /* TGx unused */","undefined")
        text = text.replace("(undefined : Regime)", "undefined")
    reader = Reader(text,c)
    reader.execution = False
    code = reader.block()
    check(reader.peek() == "<end>", "trailing context statements")
    return syntax.flatten(code), out


def field_name(key, c):
    if c:
        check(key.startswith("z"), "wrong field")
        return key[1:].replace("sizze","size")
    return key


def execute(progs, c, routine, mode, params, trace):
    """A separate environment per call. The only calls back into this
    reader are from the builder to the dispatcher and then to its leaves."""
    steps, out = progs[routine]
    prefix = "z" if c else ""
    constants = {prefix+"Regime_EL"+s[2:]:s for s in REGIMES}
    constants.update({prefix+"EL"+str(i):i for i in range(4)})
    constants.update({prefix+"SS_Secure":True,prefix+"VARange_LOWER":True,
                      "true":True,"false":False,"UNIT":"unit","undefined":"undef"})
    env = {prefix+k.replace("size","sizze" if c else "size"):v for k,v in params.items()}
    temps = {}
    blank = {k:"unknown" for k in
             ("ss","regime","vmid","asid","cnp","ia","tg","includes_s1_name",
              "includes_s2_name","includes_gpt_name")}

    def store(key, val):
        left, period, right = key.partition(".")
        if period:
            rec = env.get(left)
            check(isinstance(rec,dict) and field_name(right,c) in rec,"bad field destination "+key)
            rec[field_name(right,c)] = val
        else:
            check(key in env or key == out,"unexpected update "+key)
            env[key] = val.copy() if isinstance(val,dict) else val

    def read(key):
        if key in constants:
            return constants[key]
        if re.fullmatch(prefix+GET,key):
            return key.removeprefix(prefix)
        left, period, right = key.partition(".")
        v = env.get(left)
        check(v is not None,"missing "+key)
        if period:
            check(isinstance(v,dict),"bad field base "+key)
            v = v[field_name(right,c)]
        return v

    def getter(reg, field):
        check(re.fullmatch(GET,reg),"unknown register")
        group = "1" if routine == LEAF+"10" else "2"
        if field in ("AS","A1"):
            check(reg == "TCR_EL"+group,"wrong controls")
            trace.append("full" if field == "AS" else "select")
            return int(mode[field])
        check(field in ("ASID","CnP") and reg.startswith("TTBR"),"unknown field")
        ident = reg[4]+reg[-1]
        trace.append("read"+ident)
        return ("asid" if field == "ASID" else "cnp")+ident

    def call(fn, xs):
        if c:
            if fn in ("UINT64_C","INT64_C") and len(xs) == 1:
                return xs[0]
            if fn in ("eq_zVARange","eq_zSecurityState"):
                check(len(xs) == 2 and all(type(x) is bool for x in xs),"bad comparison")
                return xs[0] == xs[1]
            if fn.startswith("RECREATE:"):
                slot, = xs
                check(re.fullmatch(SLOT,slot) and slot not in env,"bad scratch slot")
                temps[slot] = fn.split(":")[1]
                env[slot] = dict.fromkeys(FIELDS) if temps[slot] == "zTranslationStartInfo" else None
                return "unit"
            if fn in ("COPY:zTLBContext","COPY:zTranslationStartInfo") and xs[0] == out:
                check(len(xs) == 2 and isinstance(xs[1],dict) and out not in env,"wrong publication")
                store(out,xs[1])
                return "unit"
            if fn == "CONVERT_OF:fbits:lbits":
                check(len(xs) == 2 and xs[1] is True,"bad narrowing")
                return xs[0]
            if fn == "CONVERT_OF:lbits:fbits":
                target,src,n,valid = xs
                check(temps[target] == "lbits" and valid is True and
                      ((src == 0 and n == 8) or (str(src).startswith("asid") and n == 16)),"bad widening")
                store(target,src)
                return "unit"
            if fn == "CONVERT_OF:sail_int:mach_int":
                target,n = xs
                check(temps[target] == "sail_int" and type(n) is int,"bad index")
                store(target,n)
                return "unit"
            if fn == "vector_update_subrange_lbits":
                target,src,hi,lo,zero = xs
                check(temps[target] == "lbits" and str(src).startswith("asid") and (hi,lo,zero) == (15,8,0),"wrong ASID slice")
                store(target,"low"+src[4:])
                return "unit"
            m = re.fullmatch("z_get_"+GET+"_Type_(ASID|CnP|A1|AS)",fn)
            if m:
                check(xs == (m[1],),"wrong register getter")
                return getter(m[1],m[2])
            check(fn.startswith("z"),"unknown primitive "+fn)
            fn = fn[1:]
            if fn == "undefined_TLBContext" and xs[1:] == ("unit",):
                check(temps[xs[0]] == "zTLBContext","wrong context output")
                store(xs[0],blank)
                return "unit"
            if fn == "undefined_TGx" and xs == ("unit",):
                return "undef"
            if fn in (CONTEXT,*(LEAF+i for i in LEVELS)) or re.fullmatch(r"TTBR[01]_EL[12]_read",fn):
                target, *actual = xs
                ty = "z"+fn[:-5]+"_Type" if fn.endswith("_read") else "zTLBContext"
                check(temps[target] == ty,"wrong output type")
                store(target,helper(fn,tuple(actual)))
                return "unit"
        return helper(fn,xs)

    def helper(fn,args):
        if fn == CONTEXT:
            check(routine == INFO and args == (params["regime"],"secure","address","undef"),
                  "wrong context arguments")
            return execute(progs,c,fn,mode,dict(zip(("regime","ss","va","tg"),args)),trace)
        if fn in {LEAF+i for i in LEVELS}:
            check(routine == CONTEXT and args == ("secure","address","undef"),"bad TLB call")
            trace.append("via"+fn[len(LEAF):])
            return execute(progs,c,fn,mode,dict(zip(("ss","va","tg"),args)),trace)
        unit = ("unit",) if c else ()
        if fn == "ELUsingAArch32" and args == (3,):
            trace.append("a32")
            return mode["a32"]
        if fn == "CurrentSecurityState" and args == unit:
            trace.append("security")
            return mode["secure"]
        if fn == "ELIsInHost" and args in ((0,),(2,)):
            trace.append("host"+str(args[0]))
            return mode["host"]
        if fn == "VMID_read" and args == unit:
            trace.append("vmid")
            return "vmid"
        if fn == "HaveCommonNotPrivateTransExt" and args == unit:
            trace.append("feature")
            return mode["common"]
        if fn == "AArch64_GetVARange" and args == ("address",):
            trace.append("rangeTest")
            return mode["lower"]
        if re.fullmatch(r"TTBR[01]_EL[12]_read",fn) and args == unit:
            trace.append("load"+fn[4]+fn[8])
            return fn[:-5]
        if not c and fn == "Zeros" and args == (8,):
            return 0
        raise ValueError(f"unsupported context operation {fn}{args}")

    def expr(node):
        op,*args = node
        if op == "lit":
            return int(args[0],0)
        if op == "var":
            return read(args[0])
        if op == "ref":
            return args[0]
        if op == "call":
            return call(args[0],tuple(expr(a) for a in args[1]))
        if op == "if":
            cond = expr(args[0])
            check(type(cond) is bool,"bad conditional")
            return expr(args[1] if cond else args[2])
        if op == "&":
            left = expr(args[0])
            check(type(left) is bool,"bad conjunction")
            return left and expr(args[1])
        if op in ("==","!="):
            left,right = map(expr,args)
            check(type(left) is type(right),"different operand types")
            return (left == right) == (op == "==")
        if op == "slice":
            check(args[1] == args[2] and args[1][0] == "var","bad register slice")
            return getter(expr(args[0]),args[1][1])
        raise ValueError("unknown operator "+op)

    pc = 0
    while pc < len(steps):
        op,*args = steps[pc]
        pc += 1
        if op == "declare":
            check(args[0] not in env and re.fullmatch("z(?:ga|gs|cb)z3[0-9]+",args[0]),
                  "bad local declaration")
            env[args[0]] = None
        elif op == "assign":
            key,node,_ = args
            val = expr(node)
            if not c and key == "tlbcontext" and key not in env:
                env[key] = None
                if val == "undef":
                    val = blank
            store(key,val)
        elif op == "eval":
            node, = args
            if not c and node[:2] == ("call","return"):
                result, = node[2]
                return expr(result)
            check(expr(node) in ("unit",0),"unconsumed expression")
        elif op == "return":
            return expr(args[0])
        elif op == "replace":
            check(not c and args[0] == ("slice",("var","tlbcontext.asid"),("lit","15"),("lit","8"))
                  and expr(args[1]) == 0,"wrong subrange")
            src = read("tlbcontext.asid")
            check(src.startswith("asid"),"missing ASID")
            store("tlbcontext.asid","low"+src[4:])
        elif op in ("test","jump"):
            check(pc <= args[-1] <= len(steps),"bad control edge")
            if op == "test":
                pred = expr(args[0])
                check(type(pred) is bool,"bad test")
                if pred:
                    continue
            pc = args[-1]
        elif op == "match":
            key = expr(args[0])
            for pattern,block in args[1]:
                if pattern == "_" or key == read(pattern):
                    stmt, = block
                    if stmt[0] == "assign" and stmt[1] == "tlbcontext":
                        store(stmt[1],expr(stmt[2]))
                    else:
                        check(stmt == ("eval",("lit","0")),"unexpected match arm")
                    break
            else:
                raise ValueError("unmatched regime")
        elif op == "struct":
            check(tuple(k for k,v in args[0]) == FIELDS,"bad record layout")
            env["tsi"] = {k:expr(v) for k,v in args[0]}
        else:
            raise ValueError(f"unexpected instruction {op} in {routine}")
    check(c and out in env,"no result")
    return env[out]


def observe(bodies,c):
    check(set(bodies) == set(NAMES),"incomplete context program")
    progs = {key:parse(key,body,c) for key,body in bodies.items()}
    selections = []
    for level in range(4):
        for bits in product((False,True),repeat=3):
            mode = dict(zip(("a32","host","secure"),bits))
            trace = []
            result = execute(progs,c,SELECT,mode,dict(el=level),trace)
            check(result in REGIMES,"invalid regime")
            selections.append([result,trace])
    contexts = []
    for regime in REGIMES:
        for bits in product((False,True),repeat=4):
            mode = dict(zip(("A1","AS","common","lower"),bits))
            trace = []
            params = dict(regime=regime,ss="secure",va="address",tg="undef")
            ctx = execute(progs,c,CONTEXT,mode,params,trace)
            check(ctx["includes_s1_name"] is True and ctx["includes_s2_name"] is False and
                  ctx["includes_gpt_name"] is False,"wrong TLB flags")
            if regime != "el30":
                check([ctx[k] for k in ("ss","regime","ia","tg")] ==
                      ["secure",regime,"address","undef"],"wrong TLB association")
            else:
                check(all(v == "unknown" for k,v in ctx.items() if not k.startswith("includes_")),
                      "TLB data set on default path")
            params.pop("tg")
            params.update(accdesc="access",size="length")
            events = []
            info = execute(progs,c,INFO,mode,params,events)
            expected = {k:params[k] if k in params else ctx[k] for k in FIELDS}
            check(info == expected and trace == events,"wrong translation payload")
            cnp = "zero" if type(ctx["cnp"]) is int and ctx["cnp"] == 0 else ctx["cnp"]
            contexts.append([ctx["vmid"],ctx["asid"],cnp,trace])
    return dict(selections=selections,contexts=contexts)


def controls(src, output, expected):
    changed = []
    for generated,name,key,pattern,replacement in (
        (False,"exception level",SELECT,r"ELIsInHost\(EL0\)", "ELIsInHost(EL2)"),
        (False,"common flag",LEAF+"10",r"tlbcontext\.cnp = 0b0","tlbcontext.cnp = 0b1"),
        (False,"payload field",INFO,r"vmid = tlbcontext\.vmid","vmid = tlbcontext.asid"),
        (False,"ASID width",LEAF+"20",r"15 \.\. 8","15 .. 9"),
        (False,"context flag",CONTEXT,r"includes_s2_name = false","includes_s2_name = true"),
        (True,"regime test",SELECT,r"zel == zEL1","zel == zEL2"),
        (True,"dispatcher",CONTEXT,r"zAArch64_TLBContextEL10\(","zAArch64_TLBContextEL20("),
        (True,"source register",LEAF+"10",r"zTTBR1_EL1_read\(","zTTBR0_EL1_read("),
        (True,"bit update",LEAF+"20",r"INT64_C\(15\)","INT64_C(14)"),
        (True,"context flag",CONTEXT,r"zincludes_s1_name = true","zincludes_s1_name = false"),
        (True,"field origin",INFO,r"\.zvmid;",".zasid;"),
        (True,"descriptor size",INFO,r", zsizze\);",", zva);"),
    ):
        side = output if generated else src
        body,count = re.subn(pattern,replacement,side[key],count=1)
        check(count == 1 and body != side[key], "missing context mutation "+name)
        try:
            row = observe(side | {key:body},generated)
        except (ValueError,KeyError):
            reason = "unsupported"
        else:
            check(row != expected,"accepted mutation "+name)
            reason = "different"
        changed.append(["c" if generated else "sail",name,reason])
    return changed


def project(source, model):
    spans = census.index(model)
    a,b,hashes = {},{},{}
    for key in NAMES:
        a[key], = re.findall(r"^function "+key+r" .*?^}",source,re.M | re.S)
        b[key] = model[spans["z"+key]].decode()
        hashes[key] = [sha256(text.encode()).hexdigest() for text in (a[key],b[key])]
    left,right = observe(a,False),observe(b,True)
    check(left == right, "translated contexts differ")
    return dict(sail=left,generated=right,bodies=hashes,controls=controls(a,b,left))


def witness(data):
    def tag(s):
        check(re.fullmatch(r"[A-Za-z]+[0-9]*",s),"bad constructor")
        return "."+s

    def rows(items):
        return "#["+",\n".join("⟨"+",".join([*(tag(v) for v in rest),
                "["+",".join(map(tag,es))+"]"])+"⟩" for *rest,es in items)+"]"

    def literal(key):
        t = data[key]
        return "⟨"+rows(t["selections"])+",\n"+rows(t["contexts"])+"⟩"

    return """import AddressContext
namespace NiuePay.ContextTables
open AddressContext AddressFlow AddressInstances EmulatorCallbacks EmulatorReadback
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

def source : Tables := """+literal("sail")+"""
def target : Tables := """+literal("generated")+"""

theorem sourceValid : Valid source := by decide +kernel
theorem targetValid : Valid target := by decide +kernel
theorem wrongRegime : ¬ Valid { target with selector := target.selector.reverse } :=
  by decide +kernel
theorem missingPayload : ¬ Valid { target with builder := target.builder.pop } :=
  by decide +kernel

variable {α : Type}

theorem paired (q : Config) (read : α → Read → Option α) (f : α → Event → Option α)
    (x : α) (a : Query) :
    describe source q = describe target q ∧
    play (invoke pair false (expand source q read f)) x current a =
    play (invoke pair true (expand target q read f)) x output a :=
  visible sourceValid targetValid q read f x a

theorem crossRevision (q : Config) (read : α → Read → Option α)
    (idle : ∀ x r, read x r = some x)
    (f : α → Event → Option α) (x : α) (a : Query) :
    play (invoke pair true (expand target q read f)) x output a = play f x snapshot a :=
  unchanged targetValid q read idle f x a

#print axioms sourceValid
#print axioms targetValid
#print axioms wrongRegime
#print axioms missingPayload
#print axioms paired
#print axioms crossRevision
end NiuePay.ContextTables
"""
