"""Run the two straight-line and forward-branch fragments on symbolic operands.

The projection keeps helper requests, their order, both sides of every
test, each write, and the exceptional exit. Only first-order pure arithmetic
is inlined. No R or carry read may move across a write.
"""
from copy import copy
import re

from execution_helpers_paths import HelperReader, flatten
from open_operands import check

KINDS = ("LSL","LSR","ASR","ROR","RRX")
MASK = 2**32 - 1
FLAGS = "NZCV"


def source(s):
    rd = HelperReader("{"+s+"}",False)
    code = flatten(rd.block())
    check(rd.peek()=="<end>","trailing source syntax")
    return code


def generated(k,c):
    check("wireXor" not in c,"reserved spelling")
    # The base grammar has no ^ token. Only accept a parenthesized
    # operation on two identifiers, with no subexpressions to reassociate.
    c = re.sub(r"\((z\w+) \^ (z\w+)\)",r"wireXor(\1,\2)",c)
    rd = HelperReader(c,True)
    typ,name,params = rd.c_head()
    check(name==k and len(set(n for _,n in params))==len(params),"bad header")
    code = flatten(rd.block())
    check(rd.peek()=="<end>","trailing C syntax")
    return typ,params,code


def domain(k):
    if k=="shift_n":
        return 255
    if k=="shift_t":
        return 4
    if k in ("setflags","carry"):
        return 1
    if k=="imm32":
        return MASK
    check(k in ("a","n","m","s","d","dHi","dLo"),"unknown formal "+k)
    return 15


def bounds(e):
    """A conservative range for every converted signed machine integer."""
    if type(e) is int:
        return e,e
    tag,*xs = e
    if tag=="signed":
        n = 2**(xs[0]-1)
        return -n,n-1
    if tag=="plus":
        a,b = bounds(xs[0])
        c,d = bounds(xs[1])
        return a+c,b+d
    if tag=="mul":
        terms = [x*y for x in bounds(xs[0]) for y in bounds(xs[1])]
        return min(terms),max(terms)
    if tag=="arg":
        return 0,xs[1]
    if tag=="slice":
        return 0,2**xs[1]-1
    if tag=="pack":
        return 0,2**xs[0]*bounds(xs[1])[1]+bounds(xs[2])[1]
    if tag in ("reg","shift","adc","band","bor","xor","inv"):
        return 0,MASK
    if tag=="nzcv":
        return 0,15
    check(tag in ("carry","shiftC","zero","equal","pending"),"unsupported value "+tag)
    return 0,1


def fits(e,n):
    a,b = bounds(e)
    check(0 <= a <= b < 2**n,"exceeds width "+str(n))
    return e


def cut(x,hi,lo):
    check(type(hi) is type(lo) is int and 0<=lo<=hi<64,"bad range")
    return "slice",lo,hi+1-lo,x


def pack(a,b,n):
    check(n in (1,32),"unknown concatenation")
    return "pack",n,fits(a,64-n),fits(b,n)


class Run:
    def __init__(self,c,code,env,out=None):
        self.c,self.code,self.env,self.out = c,code,env,out
        self.effects = []
        self.written = self.raised = False
        self.narrow = []
        self.visits = [0]

    def store(self,k,v):
        if k.startswith("wireTuple"):
            k = k[9:]+".ztup0"
        if ".ztup" in k:
            base,i = k.split(".ztup")
            check(base in self.env and i in ("0","1"),"bad pair")
            parts = list(self.env[base] or (None,None))
            parts[int(i)] = v
            self.env[base] = tuple(parts)
        elif k.startswith(("PSTATE.","zPSTATE.")):
            f = k.split(".")[1].removeprefix("z")
            check(len(f)==1 and f in FLAGS,"unknown flag")
            self.effects.append(("flag",3-FLAGS.index(f),fits(v,1)))
            self.written = True
        else:
            check(not self.c or k in self.env or re.fullmatch(r"zghz3\d+",k),"unknown lvalue "+k)
            self.env[k] = v

    def var(self,k):
        if k=="undefined":
            return None
        if k in ("PSTATE.C","zPSTATE.zC"):
            check(not self.written,"late carry")
            self.effects.append(("getC",))
            return ("carry",)
        if k in ("UNIT","true","false","UINT64_MAX"):
            return dict(UNIT=(),true=True,false=False,UINT64_MAX=2**64-1)[k]
        if k=="have_exception":
            check(self.raised,"unexpected exception check")
            return ("pending",)
        if re.fullmatch("z?SRType_[A-Z]+",k):
            return KINDS.index(k.split("_")[1])
        if ".ztup" in k:
            base,i = k.split(".ztup")
            v = self.env[base][int(i)]
        else:
            v = self.env.get(k)
        check(v is not None,"read before definition "+k)
        return v

    def expr(self,e):
        op,*args = e
        if op=="var":
            return self.var(args[0])
        if op=="lit":
            return int(args[0],0)
        if op=="call":
            name,params = args
            dest = params[0][1] if params and params[0][0]=="ref" else None
            values = [self.expr(x) for x in params[int(bool(dest)):]]
            if name.startswith(("CREATE:","RECREATE:","KILL:")):
                check(dest and not values,"wrong storage request")
                result = None
            elif name.startswith("COPY:"):
                check(dest and len(values)==1,"wrong copy")
                result = values[0]
            else:
                result = self.call(name,values)
            if dest:
                self.store(dest,result)
                return ()
            return result
        vs = [self.expr(x) for x in args]
        if op=="slice":
            return cut(*vs)
        a,b = vs
        if op=="pair":
            return a,b
        if op=="==":
            return "equal",a,b
        if op=="*":
            return "mul",a,b
        if op=="-":
            return a-b
        if op=="+":
            return "plus",a,b
        if op=="@":
            return pack(a,b,1 if self.out else 32)
        if op in ("<<",">>"):
            check(type(b) is int and 0<=b<64,"unsafe shift")
            return op,a,b
        if op=="|" and isinstance(a,tuple) and a[0]=="<<":
            return pack(a[1],b,a[2])
        if op=="&" and isinstance(b,tuple) and b[0]==">>":
            check(type(a) is int and a>0 and a & (a+1)==0,"non-contiguous mask")
            return cut(b[1],b[2]+a.bit_length()-1,b[2])
        if op=="&" and b==MASK and isinstance(a,tuple) and a[0]=="wireNot":
            return "inv",fits(a[1],32)
        if op in ("&","|"):
            return ("band" if op=="&" else "bor"),fits(a,32),fits(b,32)
        raise ValueError("unsupported expression "+op)

    def call(self,k,args):
        if k in ("INT64_C","UINT64_C"):
            n, = args
            check(type(n) is int and 0<=n<2**(64 if k=="UINT64_C" else 63),"literal")
            return n
        if k in ("CONVERT_OF:sail_int:mach_int","CONVERT_OF:mach_int:sail_int"):
            v, = args
            lo,hi = bounds(v)
            check(-2**63<=lo<=hi<2**63,"lossy mach_int")
            self.narrow.append((lo,hi))
            return v
        if k=="CONVERT_OF:lbits:fbits":
            a,n,order = args
            check(order is True and n in (1,8,32,64),"wrong conversion")
            check(bounds(a)==(0,2**n-1),"width disagrees with source range")
            return fits(a,n)
        if k=="CONVERT_OF:fbits:lbits":
            a,order = args
            check(order is True,"wrong order")
            return fits(a,64)
        if k=="safe_rshift":
            a,n = args
            check(a==2**64-1 and 0<=n<64,"unexpected shift")
            return a>>n
        if k=="update_fbits":
            a,i,b = args
            check(a==i==0,"bad insertion")
            return fits(b,1)
        if k=="wireNot":
            return k,args[0]
        if k=="not_vec":
            return "inv",fits(args[0],32)
        if k in ("wireXor","EOR"):
            return "xor",fits(args[0],32),fits(args[1],32)
        if k in ("Shift","Shift_C","zShift","zShift_C"):
            x,t,n,c = args
            vals = fits(x,32),fits(t,3),fits(n,8),fits(c,1)
            self.effects.append(("request",*vals))
            result = ("shift",*vals)
            return (result,("shiftC",*vals)) if k.endswith("_C") else result
        if k in ("AddWithCarry","zAddWithCarry"):
            x,y,c = args
            vals = fits(x,32),fits(y,32),fits(c,1)
            self.effects.append(("sum",*vals))
            return ("adc",*vals),("nzcv",*vals)
        if k in ("R_read","zR_read"):
            n, = args
            check(not self.written,"read after write")
            self.effects.append(("get",fits(n,4)))
            return "reg",n
        if k in ("R_set","zR_set"):
            n,v = args
            self.effects.append(("put",fits(n,4),fits(v,32)))
            self.written = True
            return ()
        if k in ("ALUWritePC","zALUWritePC","ALUExceptionReturn","zALUExceptionReturn"):
            v, = args
            self.raised = k.endswith("Return")
            self.effects.append(("exception" if self.raised else "pc",fits(v,32)))
            self.written = True
            return ()
        if k in ("IsZeroBit","zIsZeroBit","IsZero","zIsZero"):
            return "zero",args[0]
        if k in ("SInt","sail_signed"):
            a, = args
            n = 64 if a[0]=="pack" else 32
            check(bounds(a)==(0,2**n-1),"unknown signed width")
            return "signed",n,a
        if k in ("UInt","sail_unsigned"):
            return fits(args[0],64)
        if k=="zinteger_subrange":
            return cut(*args)
        if k in ("zinteger_access","bitvector_access"):
            return cut(args[0],args[1],args[1])
        if k in ("add_int","mult_int","eq_int"):
            return {"add_int":"plus","mult_int":"mul","eq_int":"equal"}[k],*args
        if k=="sub_int":
            return args[0]-args[1]
        if k=="length_lbits":
            check(bounds(args[0])==(0,MASK),"unknown length")
            return 32
        raise ValueError("unsupported primitive "+k)

    def fork(self):
        other = copy(self)
        other.env = self.env.copy()
        other.effects = self.effects.copy()
        other.narrow = self.narrow
        return other

    def path(self,i=0):
        while i<len(self.code):
            self.visits[0] += 1
            op,*args = self.code[i]
            i += 1
            if op=="declare":
                self.env[args[0]] = None
            elif op=="assign":
                self.store(args[0],self.expr(args[1]))
            elif op=="tuple":
                ns,e,body = args
                check(not body,"unsupported local block")
                for n,v in zip(ns,self.expr(e),strict=True):
                    self.store(n,v)
            elif op=="flags":
                value = self.expr(args[0])
                for n in range(4):
                    self.store("PSTATE."+FLAGS[n],cut(value,3-n,3-n))
            elif op=="eval":
                check(self.expr(args[0]) in ((),0),"discarded non-unit")
            elif op=="test":
                check(args[1]>=i,"loop")
                cond = self.expr(args[0])
                if cond[0]=="equal":
                    a,b = bounds(cond[1])
                    c,d = bounds(cond[2])
                    if b<c or d<a:
                        # Three source shift-immediate bodies test d == 15
                        # in a signature restricted to d in 0..7.
                        i = args[1]
                        continue
                return "branch",cond,self.fork().path(i),self.fork().path(args[1])
            elif op=="jump":
                check(args[0]>=i,"backward jump")
                i = args[0]
            elif op=="return":
                value = self.expr(args[0])
                if self.out:
                    return value
                check(self.c and value==(),"invalid return")
                return "finish",tuple(self.effects)
            else:
                raise ValueError("unknown instruction "+op)
        if self.out and self.c:
            return self.var(self.out)
        check(not self.c and not self.out,"missing return")
        done = ("finish",tuple(self.effects))
        # Raising skips the remaining source code. ALUExceptionReturn
        # occurs only in terminal position in the selected definitions.
        if self.raised:
            check(self.effects[-1][0]=="exception","nonterminal exception")
            return "branch",("pending",),done,done
        return done


def project(k,s,c,sig):
    params = sig["parameters"]
    names = [n for n,_,_,_ in params]
    typ,args,compiled = generated(k,c)
    check(typ=="unit" and [(t,n) for _,n,_,t in params]==list(args),"header disagreement")
    finite = sig["finite"]
    check(set(finite)=={n for n in names if domain(n)==15}
          and all(ns in (list(range(8)),list(range(16))) for ns in finite.values()),
          "bad finite argument domain")
    limits = [max(finite[n]) if n in finite else domain(n) for n in names]
    source_code = source(s)
    sa,ca = [Run(side,code,{p[int(side)]:("arg",i,limits[i])
                             for i,p in enumerate(params)})
             for side,code in ((False,source_code),(True,compiled))]
    x,y = sa.path(),ca.path()
    check(x==y,"different observable traces "+k)
    return dict(target=k,parameters=params,limits=limits,source=x,generated=y,source_steps=sa.visits[0],
                c_steps=ca.visits[0],conversions=ca.narrow)
