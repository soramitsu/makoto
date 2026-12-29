"""Resolve inner outcome predicates at their original read sites."""
import json
from pathlib import Path
import re

import execution_writes_paths as paths
import execution_writes_values as values
from execution_writes_paths import ep
from execution_dimensions import abi,check

def fold(op,args):
    if op in ("or","and"):
        v = args[-1]
        for x in reversed(args[:-1]):
            v = op,x,v
        return v
    value = args[0]
    for x in args[1:]:
        value = op,value,x
    return value


def expr(t):
    if isinstance(t,tuple):
        return paths.matches(*t)
    if m := re.fullmatch(r"pattern\(([^,]+), (\[[^]]+\])\)",t):
        return paths.matches(*m.groups())
    for tok,op in [(" | ","or"),(" & ","and"),(" == ","eq"),(" != ","ne"),
                   (" >= ","ge"),(" > ","gt"),(" <= ","le"),(" < ","lt"),(" + ","add")]:
        xs = ep.split_level(t,tok)
        if len(xs)>1:
            return fold(op,list(map(expr,xs)))
    if t.startswith("(") and t.endswith(")"):
        return expr(t[1:-1])
    if t=="PSTATE.EL":
        return "state","EL"
    if t in ("HCR_EL2[TGE]","SCTLR_EL1[UMA]"):
        return "state",t
    if t=="UInt(PSTATE.EL)":
        return "unsigned",("state","EL")
    if t=="vmrs(reg)":
        return fold("or",[paths.matches("reg",v) for v in
          ["[bitzero, bitzero, bitzero, _]","0b0101","[bitzero, bitone, bitone, _]","0b1000"]])
    if t=="ConditionPassed()":
        return ("condition",)
    if t=="HaveFP16Ext()":
        return "bool","true"
    if re.fullmatch(r"(Have\w+|LastInITBlock|CurrentInstrSet|CurrentSecurityState|IsInHost|EL2Enabled|Halted|HaltingAllowed)\(\)",t):
        return "state",abi.encode(t[:-2])
    if m := re.fullmatch(r"(\w+)\(\)\[(\w+)\]",t):
        return "get",abi.encode(m[1]),m[2]
    if m := re.fullmatch(r"(not_bool|BitCount|IsZero|IsFeatureImplemented|HaveEL)\((.+)\)",t):
        return {"not_bool":"not","BitCount":"pop","IsZero":"iszero","HaveEL":"el",
                "IsFeatureImplemented":"feature"}[m[1]],expr(m[2])
    return paths.source_expr(ep.parse_sail(t))


class Flow(paths.Flow):
    def bits(self,term):
        if term==("state","EL"):
            return 2
        return super().bits(term)

    def write(self,stmt,path):
        if stmt.operation=="zBitCount":
            return "pop",self.read(stmt.operands,stmt.line,path)
        return super().write(stmt,path)

    def tree(self,key,line,trail=()):
        if [w.operands for w in self.rows.get(key,())]==["true"]*4+["false"]:
            checks = []
            for i,w in enumerate(self.require_before(key,line)):
                conditions = [r for r in self.paths[w.line] if self.lines[r[1]].startswith("@unless ")]
                check([p for p,n,b in conditions if not b]==[r[0] for r in checks] and
                      sum(b for _,_,b in conditions)==int(i<4),"uncovered Boolean case")
                if i<4:
                    checks.append(conditions[-1])
            return fold("or",[self.pred(name,n) for name,n,_ in checks])
        return super().tree(key,line,trail)

    def read(self,raw,line,path):
        rec = lambda x:self.read(x,line,path)
        if m := re.fullmatch(r"eq_zConstraint\((z\w+), (zConstraint_\w+)\)",raw):
            return "eq",paths.c_constraint(self,m[1],line),rec(m[2])
        if raw=="zPSTATE.zEL":
            return "state","EL"
        if raw in ("z_get_HCR_EL2_Type_TGE(zHCR_EL2)","z_get_SCTLR_EL1_Type_UMA(zSCTLR_EL1)"):
            return "state",("HCR_EL2[TGE]" if "TGE" in raw else "SCTLR_EL1[UMA]")
        if re.fullmatch(r"zp\d+z3shadowz3\d+",raw):
            return self.tree(raw,line,path)
        if m := re.fullmatch(r"z(HaveEL|IsZero)\((z\w+)\)",raw):
            return "el" if m[1]=="HaveEL" else "iszero",rec(m[2])
        if m := re.fullmatch(r"zneq_anyzIE(?:InstrSet|SecurityState)z5zK\((z\w+), (z\w+)\)",raw):
            return "ne",rec(m[1]),rec(m[2])
        if m := re.fullmatch(r"eq_int\((z\w+), (z\w+)\)",raw):
            x = self.rows[m[1]]
            if len(x)==1 and x[0].operation=="COPY(sail_int)":
                ys = self.rows[x[0].operands]
                if ys and ys[0].operands=="zinit_scale":
                    return super().read(raw,line,path)
        if m := re.fullmatch(r"(z(?:Have\w+|LastInITBlock|CurrentInstrSet|CurrentSecurityState|IsInHost|EL2Enabled|Halted|HaltingAllowed))\(UNIT\)",raw):
            return "state",m[1]
        if m := re.fullmatch(r"zIsFeatureImplemented\((\w+)\)",raw):
            return "feature",rec(m[1])
        if m := re.fullmatch(r"\(((?:INT64_C\(\d+\))|z\w+) (<|>|>=|<=) ((?:INT64_C\(\d+\))|z\w+)\)",raw):
            return {"<":"lt",">":"gt","<=":"le",">=":"ge"}[m[2]],rec(m[1]),rec(m[3])
        if m := re.fullmatch(r"(gt|gteq|lt|lteq|eq_int)\((z\w+), (z\w+)\)",raw):
            return {"gt":"gt","gteq":"ge","lt":"lt","lteq":"le","eq_int":"eq"}[m[1]],rec(m[2]),rec(m[3])
        if m := re.fullmatch(r"z_get_(FPSCR_Type|EDSCR_Type)_(\w+)\((z\w+)\)",raw):
            stmt, = self.rows[m[3]]
            check(stmt.line < line and stmt.operation=="=","state read")
            fn = {"FPSCR_Type":"zFPSCR_read__1","EDSCR_Type":"zEDSCR_read"}[m[1]]
            check(stmt.operands==fn+"(UNIT)","unexpected state getter")
            return "get",fn,m[2]
        if m := re.fullmatch(r"eq_z(\w+)\((z\w+), (z\w+)\)",raw):
            return "eq",rec(m[2]),rec(m[3])
        return super().read(raw,line,path)



OBSERVATION_FIELDS = json.loads((Path(__file__).parent/"observations/fields.json").read_bytes())
REGISTER_READS = {f"z_get_{r}_Type_{k}(z{r})":f"{r}[{k}]" for r,k in OBSERVATION_FIELDS}
REGISTER_READS["zIsHCRXEL2Enabled(UNIT)"] = "zIsHCRXEL2Enabled"


class ObservedFlow(Flow):
    """Extend the C predicate reader for MOPS and system register reads."""
    def read(self,raw,line,path):
        if raw in REGISTER_READS:
            return "state",REGISTER_READS[raw]
        return super().read(raw,line,path)


def constraint(raw):
    raw = raw[11:-1].strip("()") if "is_VL" not in raw else raw[12:-2]
    ps = []
    for v in raw.replace("'","").split(" & "):
        if m := re.fullmatch(r"(\w+) in \{([\d, ]+)\}",v):
            tests = [expr(m[1]+" == "+y) for y in m[2].split(", ")]
            cur = tests[0]
            for t in tests[1:]:
                cur = "or",cur,t
            ps.append(cur)
        elif re.fullmatch(r"is_VL\((128|256|512|1024|2048)\)",v):
            ps.append(("bool","true"))
        else:
            ps.append(expr(v))
    return fold("and",ps)


def configure(s,q):
    for name in ["op","min_EL"]:
        if re.search(r"^ +(?:let )?"+name+r" : bits\(2\) = ",s.text,re.M):
            q.widths[abi.encode(name)] = 2


def align(s,q,a,b,at,line):
    if a[:1]==("and",) and a[2]==("bool","true") and b[:1]==("or",) and b[2]==("bool","false"):
        return align(s,q,a[1],b[1],at,line)
    if a==b:
        return a
    if a==("id","zc") and b[0]=="id" and b[1].startswith("zc"):
        z = paths.source_constraint(s,at)
        check(z==paths.c_constraint(q,b[1],line),"other constraint reply")
        return z
    if a[0]=="id":
        name, = [name for name in s.bindings if abi.encode(name)==a[1]]
        ep.match(s,s.expression(name),b,(name,))
        return a
    check(a[0]==b[0] and len(a)==len(b),"different predicate "+str((a,b))[:171])
    terms = []
    for x,y in zip(a,b,strict=True):
        if isinstance(x,tuple):
            terms.append(align(s,q,x,y,at,line))
        else:
            check(x==y,"other literal "+str((x,y)))
            terms.append(x)
    return tuple(terms)


def test(s,q,t,at,y,line):
    a = constraint(t) if isinstance(t,str) and t.startswith("constraint(") else expr(t)
    b = q.pred(y,line)

    if isinstance(t,tuple) and t[0]=="c":
        check(b[1][0]=="id","missing comparison")
        b = "eq",paths.c_constraint(q,b[1][1],line),b[2]
    if isinstance(t,tuple) and t[0]=="c" or isinstance(t,str) and t.startswith("c == "):
        def resolve(term):
            if term==("id","zc"):
                return paths.source_constraint(s,at)
            return tuple(resolve(z) if isinstance(z,tuple) else z for z in term)
        a = resolve(a)
    return align(s,q,paths.norm(a),paths.norm(b),at,line)


def path(s,q,a,b):
    actual,erased = [],[]
    for v,n,pol in a:
        if v=="HaveFP16Ext()" and pol:
            erased.append(("fp16",))
            continue
        if isinstance(v,tuple) and pol and len(a)-len(erased)>len(b):
            prior = [k[1] for k,m,w in actual if m==n and not w and isinstance(k,tuple)
                     and k[0]==v[0]]
            if prior and len(b)>len(actual) and b[len(actual)][2]==pol:
                try:
                    test(s,q,v,n,*b[len(actual)][:2])
                except ValueError:
                    pass
                else:
                    actual.append((v,n,pol))
                    continue
            if prior:
                size,tests = paths.compact(prior+[v[1]])
                check(q.bits(paths.source_expr(ep.parse_sail(v[0])))==size,"match width")
                erased.append(("final",size,tests))
                continue
        actual.append((v,n,pol))
    out = []
    for (v,n,side),(y,m,t) in zip(actual,b,strict=True):
        check(side==t,"opposite path")
        out.append((test(s,q,v,n,y,m),side,n,m))
    return out,erased


class Context(values.Context):
    def __init__(self,s,q,fields,tags):
        self.sail,self.c = s,q
        self.names = {abi.encode(x):x for x in s.bindings}
        self.fields,self.tags = fields,tags
        self.tables,self.prior = {},{}

    def value(self,term,sl,cl):
        op,*args = term
        rec = lambda t:self.value(t,sl,cl)
        if op=="dynamic_bit":
            x,y = map(rec,args)
            return "slice",0,1,("div",x,("shl",("num",1),y))
        if op=="id" and re.fullmatch("zEL[0-3]",args[0]):
            return "reply",args[0]
        if op in ("state","get"):
            return "reply",".".join(term)
        if op in ("in_it","pop","el","lowest","highest","feature"):
            return ("reply",op,*map(rec,args))
        if op=="gt":
            return "lt",rec(args[1]),rec(args[0])
        if op in ("le","ge"):
            x,y = map(rec,args if op=="ge" else reversed(args))
            return "eq",("lt",x,y),("num",0)
        if op in ("not","iszero"):
            return "eq",rec(args[0]),("num",0)
        return super().value(term,sl,cl)


    def local(self,key,sl,cl):
        name = self.names[key]
        s,q = self.sail,self.c
        if name=="VL":
            check(s.bindings[name]==["CurrentVL_read()"],"other VL read")
            stmt, = q.rows[key]
            init, = q.rows[stmt.operands]
            check(init.line<stmt.line<cl and init.operands=="zCurrentVL_read(UNIT)","other VL")
            return "reply","VL"
        if name in ("scale","imm16","imm"):
            return super().local(key,sl,cl)
        raw = s.expression(name)
        if raw[0]!="writes":
            if key not in q.rows:
                # The predicate matcher has already expanded this single definition.
                guard,n,_ = s.paths[name][0]
                check(n<sl,"late inlining")
                return self.value(paths.source_expr(raw),n,cl)
            return super().local(key,sl,cl)
        if key in q.rows and name!="min_EL" and not s.paths[name][0][0]:
            return super().local(key,sl,cl)
        if key in q.rows:
            a = q.tree(key,cl)
            if name=="min_EL":
                check(paths.norm(paths.source_expr(raw))==paths.norm(a),"other EL initialization")
            else:
                ep.match(s,raw,a,(name,))
            pieces = q.splits[key][1]
        else:
            matched = []
            for a,writes in q.splits.values():
                try:
                    ep.match(s,raw,a,(name,))
                except ValueError:
                    continue
                if writes[-1][1]<cl:
                    if writes not in matched:
                        matched.append(writes)
            check(len(matched)==1,"ambiguous inlining "+name)
            pieces, = matched
        guards = []
        for (sg,n,_),(cg,m,_),v in zip(s.paths[name],pieces,raw[1:],strict=True):
            check(n<sl and m<cl,"late history "+name)
            paired,_ = path(s,q,sg,cg)
            if sg and sg[0][0]=="ConditionPassed()":
                check(sg[0][2] and q.paths[cl][0]==cg[0],"ungated write")
                paired = paired[1:]
            guards.append((self.guard(paired),self.value(paths.source_expr(v),n,m)))
        first,val = guards[0]
        if first!=values.integer(1):
            check(len(guards)==2 and guards[1][0]==("eq",first,values.integer(0)),
                  "incomplete history "+name)
        for g,v in guards[1:]:
            val = ("if",g,v,val)
        return val


def path_row(k,pairs,ctx,selector,errors,assertions,defaults):
    """Resolve paired predicates at their original C and Sail read positions."""
    s,q = ctx.sail,ctx.c
    messages = []
    for ((kind,v),a,n),((other,y),b,m) in pairs:
        if kind=="call":
            detail = q.pred(*b[0][:2]) if a and a[0][0]=="ConditionPassed()" and b else None
        else:
            guard,drop = path(s,q,a,b)
            active = ctx.guard(guard)
            extra = None
            if kind=="assert":
                extra = [ctx.value(test(s,q,v,n,y,m),n,m),q.lines[m]]
            elif kind=="SetBTypeCompatible":
                extra = setter_input(ctx,y,n,m)
            detail = [active,drop,extra]
        messages.append([kind,v,n,a,other,y,m,b,detail])
    info = None if selector is None else [selector[x] for x in ("offset","gated","count","guards")]
    tail = s.text.rsplit("execute_",1)[1].partition("\n")[2]
    return [k,tail,info,errors,messages,assertions,defaults]


def setter_input(ctx,call,n,m):
    raw, = re.findall(r"zSetBTypeCompatible\((\w+)\);",call)
    if raw=="true":
        return [raw,None,None]
    write = ep.unique_write(ctx.c,raw,m,"=")
    value = None
    if key := re.fullmatch(r"zBTypeCompatible_BTI\((\w+)\)",write.operands):
        term = expr("op2[2 .. 1]")
        check(ctx.c.pred(key[1],write.line)==term,"other hint bits")
        value = ctx.value(term,n,write.line)
    return [raw,write.operands,value]
