"""Demand-driven enumeration of the enabled check and the three access traps."""
from collections import Counter
import re

from execution_helpers_paths import HelperReader
from operand_proofs import helper_c
from execution_dimensions import check

ROOT = "CheckSVEEnabled"
SUB = ("EL2Enabled","IsInHost","EL3SDDUndef","EL3SDDUndefPriority")
HELPERS = (ROOT,"CheckStreamingSVEEnabled","CheckSMEEnabled","CheckOriginalSVEEnabled",
           "SMEAccessTrap","SVEAccessTrap","AArch64_AdvSIMDFPAccessTrap",
           "ELIsInHost","IsSecureEL2Enabled","Halted","HaveSVE","HaveSME",
           "HaveVirtHostExt","HaveSecureEL2Ext","HaveEL")+SUB
FIELDS = {
    "CPACR_EL1":dict(SMEN=(24,2),FPEN=(20,2),ZEN=(16,2)),
    "CPTR_EL2":dict(SMEN=(24,2),FPEN=(20,2),ZEN=(16,2),TSM=(12,1),TFP=(10,1),TZ=(8,1)),
    "CPTR_EL3":dict(ESM=(12,1),TFP=(10,1),EZ=(8,1)),
    "EDSCR":dict(STATUS=(0,6),SDD=(16,1)),
    "HCR_EL2":dict(E2H=(34,1),TGE=(27,1)),
    "SCR_EL3":dict(EEL2=(18,1)),
}
WIDTHS = {k+"_"+f:n for k,parts in FIELDS.items() for f,(_,n) in parts.items()}
WIDTHS.update(EL=2)
PRIORITY = '"EL3 trap priority when SDD == \'1\'"'
NORMAL = ("normal",0)
INVALID = ("unsupported",0)


class SailReader(HelperReader):
    def s_stmt(self):
        if self.peek()=="return":
            self.expect("return (")
            if self.eat(")"):
                return ("return",("lit","0"))
            v = self.expr()
            self.take(")")
            return ("return",v)
        if self.eat("throw"):
            self.expect("( Error_Undefined ( ) )")
            return ("undefined",)
        if self.peek()=="except" and self.peek(1)==".":
            self.expect("except . syndrome [")
            hi = self.expr()
            self.take("..")
            lo = self.expr()
            self.expect("] =")
            return ("patch",hi,lo,self.expr())
        return super().s_stmt()


def sail(k,text):
    if k=="HaveEL":
        check(text=="function HaveEL(el) = true","HaveEL")
        return ("el",),(("return",("var","true")),)
    if k=="ELIsInHost":
        text = re.sub(r"\? if \? == EL([0-3]) =>",r"EL\1 =>",text)
        text = text.replace("return(undefined : bool)","return(undefined)")
    p = SailReader(text,False)
    name,args = p.s_head()
    body = p.block()
    check(name==k and p.peek()=="<end>","wrong source " + k)
    return args,body


def c_body(k,text):
    _,args,body = helper_c("z"+k,text)
    return tuple(n for _,n in args),body


class Need(Exception):
    pass


class Stop(Exception):
    pass


class Machine:
    def __init__(self,c,programs):
        self.c = c
        read = c_body if c else sail
        self.bodies = {k:read(k,programs[k]) for k in HELPERS}
        self.visited = Counter()

    def get(self,k):
        if k not in self.env:
            raise Need(k)
        return self.env[k]

    def field(self,k,f):
        if k=="SCR_GEN":
            check(f=="NS","SCR field")
            return self.get("ns")
        check(f in FIELDS[k],"invalid field")
        return self.get(k+"_"+f)

    def var(self,k,env):
        if k in env:
            check(env[k] is not None,"uninitialized "+k)
            return env[k]
        if k.endswith(".zsyndrome"):
            return env[k.split(".")[0]][1]
        if k=="undefined":
            return None
        if k in ("UNIT","false"):
            return 0
        if k=="true":
            return 1
        if k=="have_exception":
            return self.trap is not None
        if k=="UINT64_MAX":
            return (1<<64)-1
        if k=="current_exception" or k=="throw_location":
            return k
        if self.c:
            check(k.startswith("z"),"unknown variable "+k)
            k = k[1:].replace(".z",".").replace("zz","z")
        if k in ("PSTATE.EL","PSTATE.SM"):
            return self.get(k.split(".")[1])
        if k in FIELDS or k.startswith(("Exception_","SMEExceptionType_","FEAT_")):
            return k
        if k in ("EL0","EL1","EL2","EL3"):
            return int(k[2])
        raise ValueError("unknown global "+k)

    def expr(self,e,env):
        op,*xs = e
        if op=="var":
            return self.var(xs[0],env)
        if op=="lit":
            return int(xs[0],0)
        if op=="string":
            return xs[0]
        if op=="slice":
            k = self.expr(xs[0],env)
            check(xs[1]==xs[2] and xs[1][0]=="var","unsupported field")
            return self.field(k,xs[1][1])
        if op=="call":
            key,params = xs
            dst = params[0][1] if params and params[0][0]=="ref" else None
            values = tuple(self.expr(p,env) for p in params[1 if dst else 0:])
            v = self.call(key,values)
            if dst:
                check(dst in env or re.fullmatch(r"zghz3\d+",dst),"unknown output "+dst)
                env[dst] = v
                return 0
            return v
        a = self.expr(xs[0],env)
        if op=="not":
            return not a
        if not self.c and op in ("&","|") and (bool(a)==(op=="|")):
            return a
        b = self.expr(xs[1],env)
        if op=="==":
            return a==b
        if op=="!=":
            return a!=b
        if op==">=":
            return a>=b
        if op=="&":
            return a&b
        if op=="|":
            return a|b
        if op=="@":
            return 2*a+b
        if op=="<<":
            return a<<b
        if op==">>":
            return a>>b
        if op=="-":
            return a-b
        raise ValueError("operator "+op)

    def call(self,k,a):
        if self.c and k.startswith("z"):
            k = k[1:]
        if k.startswith("_get_"):
            bank, = a
            if k=="_get_SCRType_NS":
                check(bank=="SCR_GEN","wrong NS source")
                return self.field(bank,"NS")
            pre = "_get_"+bank+"_Type_"
            check(k.startswith(pre),"wrong getter "+k)
            return self.field(bank,k[len(pre):])
        if k in ("CREATE:zexception","KILL:zexception","RECREATE:lbits","RECREATE:sail_int"):
            check(not a,"storage arguments")
            return None
        if k=="Error_Undefined":
            check(a==(0,),"undefined constructor")
            return "Undefined"
        if k=="COPY:zexception":
            check(a==("current_exception","Undefined"),"different exception")
            self.copied = True
            return 0
        if k=="COPY:sail_string":
            check(a[0]=="throw_location" and a[1].startswith('"src/v8_base.sail:'),"throw location")
            return 0
        if k in ("CONVERT_OF:mach_int:sail_int","CONVERT_OF:sail_int:mach_int",
                 "INT64_C","UINT64_C","sail_unsigned","UInt"):
            v, = a
            return v
        if k=="CONVERT_OF:fbits:lbits":
            check(a[1]==1,"bit order")
            return a[0][1] if isinstance(a[0],tuple) and a[0][0]=="bits" else a[0]
        if k=="CONVERT_OF:lbits:fbits":
            v,n,d = a
            check(d==1,"bit order")
            if n==2:
                check(0<=v<4,"level")
                return v
            return ("bits",v,n)
        if k=="vector_update_subrange_lbits":
            x,h,l,y = a
            check(x==("bits","syndrome",25) and y[0]=="bits" and y[2]==h-l+1,"syndrome width")
            return ("bits",(h,l,y[1]),25)
        if k=="safe_rshift":
            return a[0]>>a[1]
        if k in ("not","not_bool"):
            return not a[0]
        if k in ("assert","sail_assert"):
            if not a[0]:
                raise Stop
            return 0
        if k=="IsFeatureImplemented":
            key, = a
            check(key.startswith("FEAT_"),"feature")
            return self.get(key)
        if k=="ELUsingAArch32":
            check(a[0] in (2,3),"architecture query")
            return self.get("a32"+str(a[0]))
        if k=="EDSCR_read":
            return "EDSCR"
        if k=="SCR_GEN_read":
            return "SCR_GEN"
        if k=="__IMPDEF_boolean":
            check(a==(PRIORITY,),"priority")
            return False
        if k=="ExceptionSyndrome":
            return a[0],"syndrome"
        if k=="ThisInstrAddr":
            check(a==(64,),"wrong return address")
            return "pc"
        if k=="ConditionSyndrome":
            return "condition"
        if k=="undefined_ExceptionRecord":
            return None
        if k=="AArch64_TakeException":
            level,record,pc,offset = a
            check(pc=="pc" and offset==0 and 1<=level<=3,"wrong exception arguments")
            kind = {("Exception_SVEAccessTrap","syndrome"):"sve",
                    ("Exception_AdvSIMDFPAccessTrap",(24,20,"condition")):"fp",
                    ("Exception_Uncategorized","syndrome"):"uncategorized",
                    ("Exception_SMEAccessTrap",(2,0,0)):"sme",
                    ("Exception_SMEAccessTrap",(2,0,2)):"notStreaming"}
            check(record in kind,"different syndrome "+str(record))
            check(self.trap is None,"repeated trap")
            self.trap = (kind[record],level)
            return 0
        if k in SUB:
            check(a==((0,) if self.c else ()),"helper arguments")
            return self.get(k)
        return self.invoke(k,a)

    def invoke(self,k,args):
        self.visited[k] += 1
        check(k in self.bodies,"unexpected call "+k)
        xs,body = self.bodies[k]
        if self.c and len(xs)==1 and xs[0].startswith("zgsz"):
            check(args==(0,),"unexpected unit argument")
        env = dict(zip(xs,args,strict=True))
        if not self.c:
            val, = self.source(body,env) or (0,)
            return val
        pc = 0
        while pc<len(body):
            op,*a = body[pc]
            pc += 1
            if op=="declare":
                env[a[0]] = None
            elif op=="assign":
                name = a[0]
                v = self.expr(a[1],env)
                if name.endswith(".zsyndrome"):
                    base = name.split(".")[0]
                    env[base] = (env[base][0],v)
                elif name=="have_exception":
                    check(self.copied and v==1 and self.trap is None,"invalid throw")
                    self.trap = ("undefined",0)
                else:
                    check(name in env or re.fullmatch(r"zghz3\d+",name),"external write "+name)
                    env[name] = v
            elif op=="test":
                if not self.expr(a[0],env):
                    check(pc<=a[1]<=len(body),"back edge")
                    pc = a[1]
            elif op=="jump":
                check(pc<=a[0]<=len(body),"back edge")
                pc = a[0]
            elif op=="eval":
                check(self.expr(a[0],env)==0,"discarded result")
            elif op=="return":
                return self.expr(a[0],env)
            else:
                raise ValueError("statement "+op)
        raise ValueError("missing generated return")

    def source(self,body,env):
        for op,*a in body:
            if self.trap:
                break
            if op=="assign":
                env[a[0]] = self.expr(a[1],env)
            elif op=="patch":
                env["except"] = env["except"][0],tuple(self.expr(v,env) for v in a)
            elif op=="eval":
                check(self.expr(a[0],env)==0,"unexpected statement")
            elif op=="return":
                return (self.expr(a[0],env),)
            elif op=="undefined":
                self.trap = ("undefined",0)
            elif op in ("if","match"):
                x = self.expr(a[0],env)
                if op=="if":
                    take = a[1] if x else a[2]
                else:
                    for pat,take in a[1]:
                        if pat==("_","bitzero"):
                            if x%2==0:
                                break
                        elif pat.startswith("0b"):
                            if x==int(pat,2):
                                break
                        elif pat.startswith("EL") and pat[-1].isdigit():
                            if x==int(pat[-1]):
                                break
                        elif pat==x:
                            break
                    else:
                        raise ValueError("no matching arm")
                got = self.source(take,env)
                if got:
                    return got
            else:
                raise ValueError("Sail "+op)

    def run(self,k,env):
        self.env,self.trap,self.copied = env,None,False
        try:
            v = self.invoke(k,(0,) if self.c else ())
        except Stop:
            check(k==ROOT and env.get("FEAT_SVE")==0 and env.get("FEAT_SME")==0,
                  "unexpected assertion")
            return INVALID
        if k==ROOT:
            check(v==0,"unit result")
            return self.trap or NORMAL
        check(not self.trap and v in (0,1),"control result")
        return bool(v)



def column(machine):
    nodes,counts = {},Counter()
    def walk(k,env):
        try:
            a = machine.run(k,env)
            counts[k] += 1
            return nodes.setdefault(("value",a),len(nodes))
        except Need as exc:
            name, = exc.args
        if name=="EL3SDDUndefPriority":
            check(k==ROOT and roots[name]==nodes[("value",False)],"priority")
            return walk(k,{**env,name:0})
        width = WIDTHS.get(name,1)
        def make(row):
            if len(set(row))==1:
                return row[0]
            return nodes.setdefault((name,row),len(nodes))
        return make(tuple(walk(k,{**env,name:i}) for i in range(1<<width)))
    roots = {}
    for k in SUB+(ROOT,):
        roots[k] = walk(k,{})
    return list(nodes),roots,counts


def project(left,right):
    a,u,counts = column(left)
    b,v,other = column(right)
    check(a==b and u==v and counts==other,"different decision graphs")
    roots = {k:(u[k],v[k]) for k in u}
    return (a,b),roots,counts
