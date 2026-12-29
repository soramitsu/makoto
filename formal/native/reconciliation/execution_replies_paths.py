"""Evaluate paired Sail and C helper bodies on the domains used by local writes."""
import re

import execution_helpers_paths as hp
from execution_dimensions import check

BOTH = ("DecodeImmShift","ConstrainUnpredictable","FPPointFive","FPOne","FPTwo",
        "FPRoundingMode","FPDecodeRounding","FPCR_read","FPSCR_read","__get_FPCR",
        "__get_FPSCR","FPSCR_read__1","VFPExpandImm")
EXTRA = ("undefined_SRType","__UNKNOWN_Constraint","undefined_Constraint","Zeros","Ones",
         "Bit","_get_FPCRType_RMode","Mk_FPCRType","Mk_FPCR_Type","Mk_FPSCR_Type",
         "undefined_FPRounding")
CONSTRAINTS = ("WBOVERLAPST","WBOVERLAPLD","DATAOVERLAP","BASEOVERLAP","LDPOVERLAP")
REQUESTS = ["zUnpredictable_"+k for k in CONSTRAINTS]


def parse(text,key,c):
    check(not any(k in text for k in ("secondOut","pairResult","storeBits")),"reserved word")
    if c:
        text = re.sub(r"&\(\(&(\w+)\)->ztup1\)",r"&secondOut\1",text)
    elif key=="DecodeImmShift":
        text = text.replace("return((shift_t, shift_n))","return(pairResult(shift_t, shift_n))")
        text = text.replace("range(0, 32)","int")
    elif key in ("FPOne","FPPointFive"):
        text = text.replace("return((sign @ exp) @ frac)",
                            "let result : bits(N) = (sign @ exp) @ frac; return(result)")
    elif key=="FPSCR_read":
        text = text.replace("__get_FPSCR(FPSCR_read__1()).bits","__get_FPSCR(FPSCR_read__1())")
    elif key=="FPSCR_read__1":
        text = text.replace("r.bits[7]","r.bits[7 .. 7]")
        text,n = re.subn(r"r\.bits\[(\d+) \.\. (\d+)\] = ([^;]+);",
                         r"r = storeBits(r, \1, \2, \3);",text)
        check(n==5,"FPSCR updates")
    return hp.parse(text,key,c)


class Machine(hp.Machine):
    def eval(self,node,env):
        op,*xs = node
        if op=="+":
            n = self.eval(xs[0],env)+self.eval(xs[1],env)
            check(type(n) is int and -2**63<=n<2**63,"integer addition")
            return n
        if op=="var":
            k, = xs
            if re.fullmatch(r"z?Constraint_\w+",k):
                return k.removeprefix("z")
            if k in ("zFPCR.zbits","FPCR.bits"):
                return self.fpcr
            if k in ("zFPSR.zbits","FPSR.bits"):
                return tuple(range(70,134))
            if k in ("z_FPSCR","_FPSCR"):
                bits = tuple(range(140,172))
                return hp.pad(bits) if self.c else bits
        if op=="call" and xs[1] and xs[1][0][0]=="ref" and xs[1][0][1].startswith("secondOut"):
            dest = xs[1][0][1]
            super().eval(node,env)
            self.put(env,dest[9:],1,env.pop(dest))
            return ()
        return super().eval(node,env)

    def primitive(self,key,args):
        if key=="pairResult":
            return tuple(args)
        if not self.c and key=="__UNKNOWN_Constraint":
            check(not args,"constraint arity")
            return self.choice
        if key=="Mk_FPSCR_Type":
            return args[0]
        if key=="Slice":
            a,lo,width = args
            check(0<=lo<lo+width<=len(a),"slice bounds")
            return a[lo:lo+width]
        if key=="Bit":
            check(len(args[0])==1,"single bit")
            return args[0]
        if key in ("vector_update_subrange_lbits","storeBits","update_lbits"):
            if key=="update_lbits":
                a,hi,b = args
                lo = hi
                b = hp.narrow(b,1)
            else:
                a,hi,lo,b = args
            check(0<=lo<=hi<len(a) and hi+1-lo==len(b),"update range")
            return a[:lo]+b+a[hi+1:]
        return super().primitive(key,args)


def machine(raw,c):
    m = Machine(c,{k:parse(text,k,c) for k,text in raw.items()})
    m.choice = "Constraint_NONE"
    return m


def project(m,enums):
    def bits(n,w):
        return hp.const(n,64 if m.c else w)
    def index(k,v):
        return enums[k].index(v)
    def shifts():
        out = []
        for typ in range(4):
            for amt in range(32):
                tag,n = m.invoke("DecodeImmShift",bits(typ,2),bits(amt,5))
                check(type(n) is int and 0<=n<=32,"shift amount")
                out.append([index("SRType",tag),n])
        return out
    def constraints():
        return [index("Constraint",m.invoke("ConstrainUnpredictable",k if m.c else k[1:]))
                for k in REQUESTS]
    def constants():
        out = []
        for name in ("FPPointFive","FPOne","FPTwo"):
            for sign in (0,1):
                for w in (16,32,64):
                    result = m.invoke(name,bits(sign,1),w)
                    check(len(result)==w,"floating width")
                    out.append(hp.unsigned(result))
        return out
    def rounding():
        out = []
        for i in range(4):
            v = m.invoke("FPDecodeRounding",bits(i,2))
            m.fpcr = tuple(range(2,24))+hp.const(i,2)+tuple(range(26,66))
            for name in ("FPCR_read","FPSCR_read"):
                for flags in range(1 if m.c else 128):
                    m.impdef = flags
                    data = m.invoke(name,()) if m.c else m.invoke(name)
                    check(m.invoke("FPRoundingMode",data)==v,"mode bits "+name)
            out.append(index("FPRounding",v))
        return out
    def vfp():
        out = []
        for w in (16,32,64):
            for i in range(256):
                result = m.invoke("VFPExpandImm",bits(i,8),w)
                check(len(result)==w,"immediate width")
                out.append(hp.unsigned(result))
        return out
    return dict(shifts=shifts(),constraints=constraints(),constants=constants(),
                rounding=rounding(),vfp=vfp())
