"""Derive the addition recipe and the complete byte-indexed shift wirings."""
import json
import re

import execution_helpers_paths as lang
import operand_proofs as proof
from execution_dimensions import check

KINDS = ("LSL","LSR","ASR","ROR","RRX")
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


def native(mode,raw):
    return proof.run_checker("reconciliation/a32_reader",[mode],[raw])


def project(key,s,c,sig):
    rd = lang.HelperReader("{"+s+"}",False)
    code = lang.flatten(rd.block())
    check(rd.peek()=="<end>","trailing source syntax")
    generated = proof.helper_c(key,native("prepare",c.encode()).decode())
    row = json.loads(native("project",proof.serialized([key,sig,code,generated])))
    for side in ("source","generated"):
        row[side] = proof.freeze(row[side])
    row["conversions"] = list(map(tuple,row["conversions"]))
    return row


def arithmetic(sail,c):
    p = lang.parse(sail["AddWithCarry"],"AddWithCarry",False)
    data = [sail["IsZero"],sail["IsZeroBit"],p.params,lang.flatten(p.code)]
    data.extend(proof.helper_c("z"+k,c[k]) for k in ("IsZero","IsZeroBit","AddWithCarry"))
    return proof.freeze(json.loads(native("arithmetic",proof.serialized(data))))
