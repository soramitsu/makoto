"""Exhaust the bitmask domains with symbolic high rotation bits."""
from collections import Counter
from hashlib import sha256
import json

from execution_replies_paths import Machine,check,hp,parse

EXTRA = ("integer_subrange","ROR","__id","Ones")


class Undefined(Exception):
    pass


def load(raw,c):
    name = "DecodeBitMasks"
    body = raw[name]
    if not c:
        check("raiseUndefined" not in body and "pairResult" not in body,"reserved name")
        body = body.replace("throw(Error_Undefined())","raiseUndefined()")
        body = body.replace("return((wmask, tmask))","return(pairResult(wmask, tmask))")
        return MaskMachine(c,{name:hp.parse(body,name,False)})
    code = {k:parse(raw[k],k,True) for k in (name,*EXTRA)}
    instructions = code[name].code
    traps = 0
    for i,(op,*xs) in enumerate(instructions):
        if op!="eval" or xs[0][:2]!=("call","zError_Undefined"):
            continue
        err = xs[0][2][0][1]
        check(instructions[i+1]==("eval",("call","COPY:zexception",(
               ("var","current_exception"),("var",err)))) and
              instructions[i+2]==("assign","have_exception",("var","true"),False) and
              instructions[i+3][1][:2]==("call","COPY:sail_string"),"exception setup")
        j = i+4
        while instructions[j][0]=="eval" and instructions[j][1][1].startswith("KILL:"):
            j += 1
        check(instructions[j]==("jump",len(instructions)-1) and
              instructions[-1]==("jump",len(instructions)),"exception escape")
        traps += 1
    check(traps==2,"undefined exits")
    return MaskMachine(c,code)


class MaskMachine(Machine):
    def eval(self,node,env):
        op,*xs = node
        if not self.c:
            if op=="<<":
                return self.eval(xs[0],env)<<self.eval(xs[1],env)
            if op=="<":
                return self.eval(xs[0],env)<self.eval(xs[1],env)
            if op=="slice":
                a,hi,lo = [self.eval(x,env) for x in xs]
                check(type(a) is int and lo==0 and 0<=hi<6,"difference slice")
                return hp.const(a%(2**(hi+1)),hi+1)
        return super().eval(node,env)

    def primitive(self,key,args):
        if key in ("raiseUndefined","zError_Undefined"):
            raise Undefined
        if key in ("HighestSetBit","zHighestSetBit"):
            check(len(args[0])==7,"bit scan width")
            return hp.unsigned(args[0]).bit_length()-1
        if key=="lt":
            return args[0]<args[1]
        if key=="gteq":
            return args[0]>=args[1]
        if key=="add_int":
            return args[0]+args[1]
        if key=="shl_int":
            check(args[0]==1 and 1<=args[1]<=6,"size shift")
            return args[0]<<args[1]
        if key=="CONVERT_OF:lbits:sbits":
            check(args[1] and len(args[0])<=64,"short conversion")
            return args[0]
        if key=="get_slice_int":
            n,v,i = args
            check(0<n<=6 and i==0,"integer slice")
            return hp.const(v & ((1<<n)-1),n)
        if key in ("ediv_int","div","DIV"):
            a,b = args
            check(a in (32,64) and b>0 and a%b==0,"nonintegral replication")
            return a//b
        if not self.c and key=="ROR":
            bits,r = args
            check(0<=r<len(bits),"rotation")
            return bits[r:]+bits[:r]
        return super().primitive(key,args)

    def masks(self,n,s,r,imm,m):
        def bits(x):
            return hp.pad(x) if self.c else x
        try:
            data = self.invoke("DecodeBitMasks",bits(hp.const(n,1)),
                               bits(hp.const(s,6)),bits(r),imm,m)
        except Undefined:
            return "undefined"
        except hp.InconsistentState:
            return "assertion"
        check(len(data)==2 and all(len(x)==m for x in data),"mask pair")
        return [hp.unsigned(x) for x in data]


def compressed(n,s,r,imm,m):
    k = (64*n+63-s).bit_length()-1
    if k<1:
        return "undefined"
    size = 1<<k
    if size>m:
        return "assertion"
    count = s%size
    if imm and count==size-1:
        return "undefined"
    d = (count-r)%size
    raw = (1<<(count+1))-1
    bitmask = (1<<size)-1
    rot = ((raw>>r) | (raw<<(size-r))) & bitmask
    repeats = ((1<<m)-1)//bitmask
    return [rot*repeats,((1<<(d+1))-1)*repeats]


def project(s,c):
    left,right = load(s,False),load(c,True)
    cases = Counter()
    digest = sha256()
    for n in range(2):
        for selector in range(64):
            for imm in (False,True):
                for width in (32,64):
                    length = (64*n+63-selector).bit_length()-1
                    low = length if length>0 and (1<<length)<=width else 0
                    for r in range(1<<low):
                        rot = tuple((r>>i)&1 if i<low else i+2 for i in range(6))
                        a = left.masks(n,selector,rot,imm,width)
                        b = right.masks(n,selector,rot,imm,width)
                        check(a==b==compressed(n,selector,r,imm,width),"different bitmask")
                        cases[a if isinstance(a,str) else "pair"] += 1<<(6-low)
                        digest.update(json.dumps([n,selector,imm,width,low,r,a,b]).encode())
    check(sum(cases.values())==32768,"incomplete mask domain")
    return dict(cases=cases,digest=digest.hexdigest(),source_steps=left.count,c_steps=right.count)
