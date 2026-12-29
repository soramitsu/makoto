"""Follow register routes into physical globals for the A32 User and A64 banks."""
import re
import execution_helpers_paths as lang
from concrete_scalar_helpers import Machine,parse
from execution_dimensions import check
from operand_proofs import digest

COMMON = ("R_read","R_set","Rmode_read","Rmode_set","LookUpRIndex","RBankSelect","X_read","X_set")
C_ONLY = ("get_R","set_R","set_R_bits","read_gpr","write_gpr","write_gpr_bits")


def physical(i):
    check(0<=i<=30,"physical register")
    return tuple(1000+i*64+j for j in range(64))


class Locals(dict):
    def __init__(self,machine,env):
        super().__init__(env)
        self.machine = machine

    def __getitem__(self,k):
        if re.fullmatch("zR[0-9]+",k):
            return physical(int(k[2:]))
        return super().__getitem__(k)

    def __setitem__(self,k,v):
        if re.fullmatch("zR[0-9]+",k):
            self.machine.events.append((int(k[2:]),v))
        else:
            super().__setitem__(k,v)


class Registers(Machine):
    def compiled(self,p,env):
        return super().compiled(p,Locals(self,env))

    def eval(self,node,env):
        if node[0]=="var":
            name = node[1].removeprefix("z")
            if name in ("M32_User","PSTATE.M","PSTATE.zM"): return 16
            if name=="M32_Monitor": return 22
            if name in ("SS_Secure","Unpredictable_ZEROUPPER"): return name
        if node[0]=="<=":
            return self.eval(node[1],env)<=self.eval(node[2],env)
        return super().eval(node,env)

    def primitive(self,k,args):
        if k=="zneq_anyzIESecurityStatez5zK": return args[0]!=args[1]
        if k=="CONVERT_OF:sbits:fbits":
            x,w,b = args
            check(b is True,"direction")
            return lang.narrow(x,lang.unsigned(w))
        if k in ("zget_R","zset_R"):
            return self.invoke(k[1:],*args)
        if k in ("BadMode","zBadMode"):
            check(args==[16],"User mode")
            return False
        if k in ("zCurrentSecurityState","CurrentSecurityState"):
            return "SS_Secure" if self.secure else "SS_NonSecure"
        if k in ("zHaveAArch64","HaveAArch64"): return self.a64
        if k=="ConstrainUnpredictableBool":
            check(args==["Unpredictable_ZEROUPPER"],"wrong unpredictable")
            return False
        if k=="RBankSelect":
            check(len(args)==8 and args[0]==16,"first RBankSelect arm")
            return args[1]
        if k=="_R":
            return physical(args[0])
        if k=="emit":
            self.events.append(tuple(args))
            return ()
        if k=="emitBits":
            i,hi,lo,v = args
            old = physical(i)
            check(0<=lo<=hi<64 and len(v)==hi-lo+1,"write width")
            self.events.append((i,old[:lo]+v+old[hi+1:]))
            return ()
        return super().primitive(k,args)


def source(base):
    for k,params,end in (("read_gpr","n",""),("write_gpr","n, v"," = v"),
                         ("write_gpr_bits","n, hi, lo, v","[hi .. lo] = v")):
        body, = re.findall(r"^function "+k+r"\(.*?^}",base,re.M|re.S)
        cases = ", ".join((str(i) if i<30 else "_")+" => R"+str(i)+end for i in range(31))
        check(" ".join(body.split())==f"function {k}({params}) = {{ match n {{ {cases} }} }}",
              "Sail physical route "+k)
    text = " ".join(base.split("$else\nval get_R :")[1].split())
    for line in ["function get_R(n) = read_gpr(n) val set_R :",
                 "function set_R(n, v) = write_gpr(n, v) val set_R_bits :",
                 "function set_R_bits(n, hi, lo, v) = { write_gpr_bits(n, hi, lo, v) } "
                 "$endif overload _R = {get_R, set_R, set_R_bits}"]:
        check(line in text,"Sail scalar bank dispatch")
    out = {}
    for k in COMMON:
        s, = re.findall("^function "+k+r" [^=\n]+ = \{.*?^}",base,re.M|re.S)
        if k=="RBankSelect":
            check(" ".join(s.split()).startswith(
                "function RBankSelect (mode, usr, fiq, irq, svc, abt, und, hyp) = { "
                "match mode { ? if ? == M32_User => usr,"),"User first match")
            continue
        if k=="Rmode_set":
            check("emit" not in s,"reserved output")
            s = s.replace("_R(n, 31, 0) = value_name","emitBits(n, 31, 0, value_name)")
            s = s.replace("_R(LookUpRIndex(n, mode), 31, 0) = value_name",
                          "emitBits(LookUpRIndex(n, mode), 31, 0, value_name)")
            s = s.replace("_R(LookUpRIndex(n, mode)) = ZeroExtend(value_name, 64)",
                          "emit(LookUpRIndex(n, mode), ZeroExtend(value_name, 64))")
            out[k] = lang.parse(s,k,False)
        else:
            out[k] = parse(k,s,False)
    return Registers(False,out)


def route(m,case):
    k,i,w,secure,a64 = case
    m.begin()
    m.secure,m.a64 = secure,a64
    value = tuple(range(2,w+2))
    a32 = k[0]=="R"
    args = [i] if a32 else [i,w]
    if k.endswith("read"):
        actual = m.invoke(k,*args)
        expected = physical(i)[:w] if i!=31 else (0,)*w
        check(actual==(lang.pad(expected) if a32 and m.c else expected) and not m.events,
              "read "+str(case))
        return case,expected
    m.invoke(k,*args,lang.pad(value) if a32 and m.c else value)
    result = value+physical(i)[32:] if a32 else lang.pad(value)
    expected = [(i,result)] if i!=31 else []
    check(m.events==expected,"write "+str(case))
    return case,expected


def checked(base,model,spans):
    for k,b in (("User","10000"),("Monitor","10110")):
        check(f"let M32_{k} : bits(5) = 0b{b}" in base and
              re.search(rb"(zgsz[0-9]+) = UINT64_C\(0b"+b.encode()+
                        rb"\);\s+zM32_"+k.encode()+rb" = \1;",model),
              "mode value")
    s = source(base)
    text = {k:model[spans["z"+k]].decode() for k in COMMON+C_ONLY}
    c = Registers(True,{k:parse(k,v,True) for k,v in text.items()})
    cases = [(k,i,32,secure,a64) for k in ("R_read","R_set") for i in range(15)
             for secure in (False,True) for a64 in (False,True)]
    cases += [(k,i,w,False,True) for k in ("X_read","X_set") for i in range(32)
              for w in ((8,16,32,64) if k=="X_read" else (32,64))]
    rows = [route(s,case) for case in cases]
    check(rows==[route(c,case) for case in cases],"register routes")
    return dict(routes=rows,base=digest(base.encode()),c={k:digest(v.encode()) for k,v in text.items()})
