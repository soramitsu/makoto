"""Derive the addition recipe and the complete byte-indexed shift wirings."""
import re

import execution_helpers_paths as lang
from effect_a32_reader import KINDS,MASK,Run,cut,pack
from open_operands import check

SHIFTS = ("Shift","Shift_C",*(x+"_C" for x in KINDS))
BOTH = (*SHIFTS,"AddWithCarry","IsZeroBit")


def sources(files,model,index):
    text = "\n".join((files["src/builtins.sail"],files["src/v8_base.sail"]))
    def find(k):
        s, = re.findall("^function "+k+r" [^=\n]+ = \{.*?^}",text,re.M|re.S)
        return s
    sail = {k:find(k) for k in BOTH}
    for k in ("Bit","IsZero"):
        sail[k], = re.findall("^function "+k+r"\(.*$",files["src/prelude.sail"],re.M)
    c = {k:model[index["z"+k]].decode() for k in [*sail,"__id"]}
    return sail,c


def machine(sail,c):
    check(sail["Bit"]=="function Bit(b) = b[0]","wrong source bit selector")
    def form(k):
        s = sail[k]
        if k in ("LSL_C","LSR_C","ASR_C"):
            s = re.sub(r"^    \((sail_\w+\(x, shift\), \[carry_out\])\)$",
                       r"    return((\1))",s,flags=re.M)
        if k=="RRX_C":
            check("wireRRX" not in s,"reserved token")
            s = s.replace("[(x >> 1) with ('N - 1) = Bit(carry_in)]",
                          "wireRRX(x, 1, 'N - 1, Bit(carry_in))")
        return lang.parse(s,k,False)
    return (ShiftMachine(False,{k:form(k) for k in SHIFTS}),
            ShiftMachine(True,{k:lang.parse(c[k],k,True) for k in (*SHIFTS,"Bit","__id")}))


class ShiftMachine(lang.Machine):
    def invoke(self,k,*args):
        if self.c:
            return super().invoke(k,*args)
        p = self.bodies[k]
        env = dict(zip(p.params,args,strict=True))
        env.update(N=len(args[0]),bitzero=(0,))
        v,done = self.source(p.code,env)
        check(done,"no shift result")
        return v

    def eval(self,e,env):
        if e[0]=="<=":
            return self.eval(e[1],env)<=self.eval(e[2],env)
        return super().eval(e,env)

    def primitive(self,k,args):
        if k=="zneq_int":
            return args[0]!=args[1]
        if k in ("lteq","gteq"):
            a,b = args
            return a<=b if k=="lteq" else a>=b
        if k=="Bit":
            return args[0][:1]
        if k=="wireRRX":
            x,d,n,v = args
            return self.primitive("update_lbits",[lang.shift(x,d,False),n,v])
        if k=="update_lbits":
            x,n,v = args
            check(0<=n<len(x),"bit index")
            return x[:n]+lang.narrow(v,1)+x[n+1:]
        if k in ("arith_shiftr","sail_arith_shiftright"):
            x,n = args
            check(n>=0,"arithmetic shift")
            return x[n:]+(x[-1],)*min(n,len(x))
        if k in ("shiftl","shiftr","sail_shiftleft","sail_shiftright"):
            x,n = args
            return lang.shift(x,min(n,len(x)),k in ("shiftl","sail_shiftleft"))
        return super().primitive(k,args)


def wires(m,amount,t):
    data = tuple(range(2,34))
    carry = (34,)
    params = data,"SRType_"+t,amount,lang.pad(carry) if m.c else carry
    try:
        word,flag = m.invoke("Shift_C",*params)
    except lang.InconsistentState:
        check(t=="RRX" and amount!=1,"unexpected assertion")
        try:
            m.invoke("Shift",*params)
        except lang.InconsistentState:
            return ()
        raise ValueError("missing wrapper assertion")
    check(t!="RRX" or amount==1,"RRX assertion omitted")
    check(m.invoke("Shift",*params)==word and len(word)==32,"different Shift")
    xs = word+lang.narrow(flag,1)
    check(all(x in (0,*data,*carry) for x in xs),"non-wire result")
    return xs


def shifts(sail,c):
    result = []
    for m in machine(sail,c):
        table = [[wires(m,n,k) for n in range(256)] for k in KINDS]
        check(sum(bool(x) for row in table for x in row)==1025,"shift domain")
        result.append(table)
    check(result[0]==result[1],"different bit or carry wiring")
    return result


class Adder(Run):
    def call(self,k,args):
        if k=="zeros":
            check(args==[32],"width")
            return 0
        if k=="eq_bits":
            check(args[1]==0,"zero comparison")
            return "zero",args[0]
        return super().call(k,args)


def arithmetic(sail,c):
    check(sail["IsZero"]=="function IsZero(x) = (x == sail_zeros('n))","zero test")
    check(sail["IsZeroBit"].split()=="function IsZeroBit x = { return(if IsZero(x) then 0b1 else 0b0) }".split(),
          "source flag convention")
    x,y,ci = ("arg",0,MASK),("arg",1,MASK),("arg",2,1)
    for k in ("IsZero","IsZeroBit"):
        p = lang.parse(c[k],k,True)
        r = Adder(True,p.code,dict(zip(p.params,[x],strict=True)),True)
        v = r.path()
        zero = ("zero",x)
        check(v==(zero if k=="IsZero" else ("branch",zero,1,0)) and not r.effects,
              "generated zero result")
    def one(side):
        k = "AddWithCarry"
        p = lang.parse((c if side else sail)[k],k,side)
        env = dict(zip(p.params,[x,y,ci],strict=True))
        code = p.code
        if side:
            env[p.out] = None
        else:
            env["N"] = 32
            def expand(st):
                if st[0]!="assign" or st[2][0]!="if":
                    return st
                _,name,(_,cond,a,b),mode = st
                return "if",cond,(("assign",name,a,mode),),(("assign",name,b,mode),)
            code = lang.flatten([expand(s) for s in code])
        return Adder(side,code,env,p.out or True).path()
    # Check every combination, also the branches inconsistent with
    # one another on actual integers. Each terminal must pack NZCV.
    def signed(x):
        return "signed",32,x
    def total(x,y):
        return "plus",("plus",x,y),ci
    u = total(x,y)
    s = total(signed(x),signed(y))
    z = cut(u,31,0)
    n = cut(z,31,31)
    def overflow(head):
        return "branch",("equal",signed(z),s),(z,pack(head,0,1)),(z,pack(head,1,1))
    def carry(head):
        return "branch",("equal",z,u),overflow(pack(head,0,1)),overflow(pack(head,1,1))
    tree = "branch",("zero",z),carry(pack(n,1,1)),carry(pack(n,0,1))
    a,b = one(False),one(True)
    check(a==b==tree,"addition result, packing or flag test")
    return a,b
