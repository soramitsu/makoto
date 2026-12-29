"""Partial evaluator for the pinned helper bodies.

One symbol per bit, LSB first. An operation that cannot be evaluated
without testing an unknown bit is rejected. Only the low byte of an
immediate, carry-in and the unaffected FPCR bits are symbolic.
"""
from dataclasses import dataclass
import re

from decode_syntax import Reader, flatten, require as check
from top_reader import ControlReader

ENUMS = ("SRType","ShiftType","ExtendType","FPRounding")
MATCH = re.compile(r"z?(?:SRType|ShiftType|ExtendType|FPRounding)_\w+")
BOTH = ("FPDecodeRounding","FPRoundingMode","DecodeRegShift","DecodeRegExtend",
        "DecodeShift","A32ExpandImm","T32ExpandImm","AdvSIMDExpandImm",
        "VFPExpandImm","FPDecodeRM","asl_Int","FPCR_read","A32ExpandImm_C",
        "T32ExpandImm_C","Shift_C","ROR_C","UsingAArch32","HaveAArch64","__get_FPCR")
EXTRA = ("_get_FPCRType_RMode","Mk_FPCRType","Mk_FPCR_Type","undefined_SRType",
         "undefined_FPRounding","Zeros","Ones")


class HelperReader(ControlReader):
    def __init__(self, text, c):
        check("wireNot" not in text and "wireTuple" not in text, "reserved word")
        if c:
            text = re.sub(r"~\((\w+)\)",r"wireNot(\1)",text)
            text = re.sub(r"\(\*\(&(zcbz3\d+)\)\)", r"&\1",text)
            text = re.sub(r"&\(\(&(\w+)\)->ztup0\)",r"&wireTuple\1",text)
        else:
            text = re.sub(r"undefined : (?:ExtendType|FPRounding|ShiftType)\)", "undefined)",text)
            text = text.replace("(value_name, carry_in)\n    }","wireTuple(value_name, carry_in)\n    }")
            text = text.replace("__get_FPCR(FPCR).bits","__get_FPCR(FPCR)")
        # Leave ordinary subtraction intact. This fragment has no top-level traps.
        Reader.__init__(self,text,c)
        self.local_labels = set()

    def c_stmt(self):
        # Only the isolated dummy return on the exception exit uses this initializer.
        if self.peek() == "struct" and self.peek(3) == "=":
            self.take()
            ty,name = self.ident(),self.ident()
            self.expect("= { .")
            first = self.ident()
            self.expect("= UINT64_C ( 0xdeadc0de )")
            if first == "ztup0":
                self.expect(", . ztup1 = UINT64_C ( 0xdeadc0de )")
            else:
                check(first == "zbits","unsupported C initializer")
            self.expect("} ;")
            return (("declare",name,"struct:"+ty),("dead",))
        return super().c_stmt()

    def s_stmt(self):
        if self.peek() == "return" and self.peek(3) == "(":
            self.take("return")
            return ("return",self.expr())
        if self.peek() == "match":
            return Reader.s_stmt(self)
        return super().s_stmt()

    def arm(self):
        return Reader.arm(self)


class EnableReader(HelperReader):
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


def enable_source(k,text):
    if k=="HaveEL":
        check(text=="function HaveEL(el) = true","HaveEL")
        return ("el",),(("return",("var","true")),)
    if k=="ELIsInHost":
        text = re.sub(r"\? if \? == EL([0-3]) =>",r"EL\1 =>",text)
        text = text.replace("return(undefined : bool)","return(undefined)")
    p = EnableReader(text,False)
    name,args = p.s_head()
    body = p.block()
    check(name==k and p.peek()=="<end>","wrong source " + k)
    return args,body


@dataclass
class Body:
    params: tuple
    code: tuple
    out: str | None


def parse(text,k,c):
    rd = HelperReader(text,c)
    target = None
    if c:
        typ,name,pairs = rd.c_head()
        check(name == "z"+k, "wrong C header")
        if typ == "void":
            (ptr,target),*pairs = pairs
            check(ptr.endswith("*"),"missing result pointer")
        params = tuple(n for _,n in pairs)
    else:
        name,params = rd.s_head()
        check(name == k,"wrong Sail header")
    body = rd.block()
    check(rd.peek() == "<end>","trailing definition")
    return Body(params,flatten(body) if c else body,target)


# A token is 0, 1, a positive symbol starting at 2, or its negative.
def const(n,w):
    check(0 <= n < 2**w and 0 < w <= 64,"invalid literal or width")
    return tuple(n >> i & 1 for i in range(w))


def unsigned(bits):
    check(isinstance(bits,tuple) and len(bits) > 0 and all(x in (0,1) for x in bits),
          "control or integer conversion depends on symbolic data")
    return sum(x<<i for i,x in enumerate(bits))


def pad(x,w=64):
    check(isinstance(x,tuple) and len(x) <= w, "unexpected extension")
    return x + (0,)*(w-len(x))


def narrow(x,w):
    check(len(x) >= w > 0 and not any(x[w:]),"lossy narrowing")
    return x[:w]


def shift(x,k,left):
    check(0 <= k <= len(x),"invalid shift")
    return ((0,)*k+x)[:len(x)] if left else x[k:]+(0,)*k


def combine(a,b,conjunction):
    def bit(x,y):
        if x == y:
            return x
        if x not in (0,1):
            x,y = y,x
        check(x in (0,1),"unsupported nonlinear bit operation")
        return (y if x else 0) if conjunction else (1 if x else y)
    return tuple(bit(x,y) for x,y in zip(a,b,strict=True))


def complement(x):
    return tuple(1-y if y in (0,1) else -y for y in x)


def literal(s):
    if s.startswith(("0b","0x")):
        return const(int(s,0),(len(s)-2)*(4 if s.startswith("0x") else 1))
    return int(s)


def equal(a,b):
    if isinstance(a,tuple):
        return unsigned(a) == unsigned(b)
    return a == b


class InconsistentState(Exception):
    pass


class Reserved(Exception):
    pass


@dataclass
class Machine:
    c: bool
    bodies: dict
    fpcr: tuple = ()
    impdef: int = 127
    aa64: int = 15
    a32: bool = False
    carry: tuple = (10,)
    count: int = 0
    pending: bool = False

    def invoke(self,key,*args):
        p = self.bodies[key]
        env = dict(zip(p.params,args,strict=True))
        if not self.c and key in ("Shift_C","ROR_C","asl_Int"):
            env["N"] = len(args[0])
        if self.c:
            result = self.compiled(p,env)
            if self.pending:
                check(key == "AdvSIMDExpandImm" and result == const(0xdeadc0de,64),
                      "exception did not reach the dummy return")
                self.pending = False
                raise Reserved
            return result
        value,done = self.source(p.code,env)
        check(done,"missing source return "+key)
        return value

    def source(self,code,env):
        last = None
        for instr in code:
            self.count += 1
            kind,*xs = instr
            if kind == "return":
                return self.eval(xs[0],env),True
            if kind == "eval":
                last = self.eval(xs[0],env)
                continue
            if kind == "assign":
                name,exp,_ = xs
                env[name] = self.eval(exp,env)
                continue
            if kind == "if":
                exp,yes,no = xs
                arm = yes if self.test(self.eval(exp,env)) else no
            elif kind == "match":
                val = self.eval(xs[0],env)
                arm = next(body for tag,body in xs[1] if tag == "_" or
                           equal(val,literal(tag) if tag.startswith("0") else tag))
            elif kind == "tuple":
                keys,exp,arm = xs
                env.update(zip(keys,self.eval(exp,env),strict=True))
            else:
                raise ValueError("Sail instruction "+kind)
            last,done = self.source(arm,env)
            if done:
                return last,done
        return last,False

    def compiled(self,p,env):
        pc = 0
        while pc < len(p.code):
            self.count += 1
            kind,*xs = p.code[pc]
            pc += 1
            if kind == "declare":
                env[xs[0]] = None
            elif kind == "jump":
                check(xs[0] >= pc,"loop")
                pc = xs[0]
            elif kind == "test":
                if not self.test(self.eval(xs[0],env)):
                    pc = xs[1]
            elif kind == "assign":
                name,exp,_ = xs
                value = self.eval(exp,env)
                if name.endswith(".zbits"):
                    name = name[:-6]
                if ".ztup" in name:
                    self.put(env,name.split(".")[0],int(name[-1]),value)
                else:
                    env[name] = value
            elif kind == "eval":
                self.eval(xs[0],env)
            elif kind == "return":
                check(p.out is None, "unexpected early return")
                return self.eval(xs[0],env)
            else:
                raise ValueError("unsupported C operation "+kind)
        check(p.out is not None and env.get(p.out) is not None,"missing C return")
        return env[p.out]

    @staticmethod
    def test(x):
        check(type(x) is bool,"nonboolean branch")
        return x

    @staticmethod
    def put(env,name,j,v):
        x = list(env.get(name) or (None,None))
        check(len(x) == 2,"wrong pair")
        x[j] = v
        env[name] = tuple(x)

    def eval(self,node,env):
        op,*xs = node
        if op == "var":
            k, = xs
            if k in ("undefined","true","false","UNIT","have_exception","UINT64_MAX"):
                return dict(undefined=None,true=True,false=False,UNIT=(),have_exception=self.pending,
                            UINT64_MAX=const(2**64-1,64))[k]
            if re.fullmatch(r"z?FEAT_AA64EL[0-3]",k):
                return int(k[-1])
            if MATCH.fullmatch(k):
                return k.removeprefix("z")
            if k in ("zPSTATE.zC","PSTATE.C"):
                return pad(self.carry) if self.c else self.carry
            if k in ("zPSTATE.znRW","PSTATE.nRW"):
                return const(int(self.a32),64 if self.c else 1)
            if k in ("zFPCR","FPCR"):
                return self.fpcr
            if ".ztup" in k:
                return env[k.split(".")[0]][int(k[-1])]
            return env[k.removesuffix(".zbits").removesuffix(".bits")]
        if op == "lit":
            return literal(xs[0])
        if op == "string":
            return xs[0]
        if op == "block":
            return self.source(xs[0],env)[0]
        if op == "call":
            key,args = xs
            if key in ("INT64_C","UINT64_C"):
                check(len(args) == 1 and args[0][0] == "lit","bad C literal")
                n = int(args[0][1],0)
                if key == "UINT64_C":
                    return const(n,64)
                check(n < 2**63,"signed literal")
                return n
            ptr = args and args[0][0] == "ref"
            dst = args[0][1] if ptr else None
            values = [self.eval(node,env) for node in args[1 if ptr else 0:]]
            if ptr and key.startswith(("CREATE:","KILL:","RECREATE:")):
                check(not values,"unexpected management arguments")
                env[dst] = None
                return ()
            if key.startswith("COPY:"):
                check(ptr and len(values)==1,"bad copy")
                res = values[0]
            else:
                res = self.primitive(key,values)
            if ptr:
                if dst.startswith("wireTuple"):
                    self.put(env,dst[9:],0,res)
                else:
                    env[dst] = res
                return ()
            return res
        a = self.eval(xs[0],env)
        if op == "not":
            return not self.test(a)
        if op == "slice":
            if xs[1:] == [("var","RMode"),("var","RMode")]:
                return a[22:24]
            hi,lo = (self.eval(v,env) for v in xs[1:])
            check(0 <= lo <= hi < len(a),"invalid slice")
            return a[lo:hi+1]
        if op == "if":
            return self.eval(xs[1 if self.test(a) else 2],env)
        b = self.eval(xs[1],env)
        if op == "pair":
            return a,b
        if op in ("==","!="):
            return equal(a,b) == (op == "==")
        if op in ("|","&"):
            if type(a) is bool:
                return (a and b) if op == "&" else (a or b)
            return combine(a,b,op=="&")
        if op in ("<<",">>"):
            check(0 <= b < 64 and len(a) == 64,"unsafe C shift")
            return shift(a,b,op=="<<")
        if op == "@":
            return b+a
        if op == "-":
            return a-b
        if op == "*":
            return a*b
        if op == ">":
            return a>b
        if op == ">=":
            return a>=b
        raise ValueError("unsupported expression "+op)


    def primitive(self,key,args):
        k = key.removeprefix("z") if self.c and key not in ("zeros","zero_extend") else key
        if k in self.bodies:
            return self.invoke(k,*args)
        if k == "IsFeatureImplemented":
            level, = args
            check(type(level) is int and 0 <= level < 4,"feature bit")
            return bool(self.aa64 & (1<<level))
        if k == "HaveAArch32":
            return True
        if k == "ReservedEncoding":
            if self.c:
                self.pending = True
                return ()
            raise Reserved
        if k == "__IMPDEF_boolean":
            check(len(args) == 1 and "IMPLEMENTED" in args[0],"unrecognized implementation choice")
            v = self.impdef & 1
            self.impdef >>= 1
            return bool(v)
        if k in ("Mk_FPCRType","Mk_FPCR_Type","constraint"):
            a, = args
            return a
        if k in ("assert","sail_assert"):
            if not self.test(args[0]):
                raise InconsistentState
            return ()
        if k == "wireTuple":
            return tuple(args)
        if k == "UNDEFINED:lbits":
            return None
        if k in ("Zeros","Ones","zeros","sail_ones"):
            n, = args
            check(0 < n <= 64,"unexpected zero/one length")
            return (int(k in ("Ones","sail_ones")),)*n
        if k in ("not","not_bool"):
            return not self.test(args[0])
        if k in ("wireNot","not_vec"):
            return complement(args[0])
        if k == "length_lbits":
            return len(args[0])
        if k in ("UInt","sail_unsigned","sail_signed","SInt"):
            x, = args
            n = unsigned(x)
            return n-2**len(x) if k in ("sail_signed","SInt") and x[-1] else n
        if k in ("gt","eq_int","eq_zSRType","zneq_int"):
            a,b = args
            return a > b if k == "gt" else a != b if k == "zneq_int" else equal(a,b)
        if k == "bitvector_access":
            x,i = args
            check(0 <= i < len(x),"invalid bitvector access")
            return pad((x[i],))
        if k == "update_fbits":
            a,i,b = args
            check(0 <= i < 64,"bit insertion")
            return a[:i]+narrow(b,1)+a[i+1:]
        if k == "safe_rshift":
            a,n = args
            return shift(a,min(n,64),False)
        if k in ("LSL","LSR","shiftl","shiftr"):
            return shift(*args,k in ("LSL","shiftl"))
        if k == "or_bits":
            return combine(*args,False)
        if k == "append_fs":
            a,n,b = args
            return b+narrow(a,n)
        if k == "append_sf":
            a,b,n = args
            return narrow(b,n)+a
        if k == "append_ss":
            a,b = args
            return b+a
        if k == "CONVERT_OF:lbits:fbits":
            x,n,flag = args
            check(flag,"bit order")
            return narrow(x,unsigned(n))
        if k in ("CONVERT_OF:sbits:lbits","CONVERT_OF:fbits:lbits"):
            x,flag = args
            check(flag and 1 <= len(x) <= 64,"short bitvector conversion")
            return x if "sbits" in k else pad(x)
        if k in ("CONVERT_OF:sail_int:mach_int","CONVERT_OF:mach_int:sail_int"):
            x, = args
            check(type(x) is int and -2**63 <= x < 2**63,"signed conversion")
            return x
        if k in ("ZeroExtend","zero_extend"):
            return pad(*args)
        if k in ("replicate_bits","Replicate"):
            x,n = args
            check(0 < len(x)*n <= 64,"replication")
            return x*n
        if k == "mult_int":
            return args[0]*args[1]
        if k == "sub_int":
            return args[0]-args[1]
        if k in ("MOD","emod_int"):
            check(args[0] >= 0 and args[1] > 0,"bad divisor")
            return args[0]%args[1]
        raise ValueError("unsupported primitive "+key)


def project(s,c):
    byte = tuple(range(2,10))
    def both(k,*args):
        def invoke(m):
            try:
                params = [(pad(a) if m.c else a) if isinstance(a,tuple) else a for a in args]
                return m.invoke(k,*params)
            except Reserved:
                return "reserved"
            except InconsistentState:
                return "assertion"
        a,b=invoke(s),invoke(c)
        if isinstance(a,tuple):
            check(isinstance(b,tuple),"different outcome "+k)
            b = narrow(b,len(a))
            check(len(a) in (16,32,64) and all(-9 <= bit <= 9 and bit != -1 for bit in a),
                  'unexpected symbolic output')
        check(a == b, f"different {k}: {a} {b}")
        return a,b
    enum={}
    for k in ("DecodeRegShift","DecodeShift","DecodeRegExtend","FPDecodeRM","FPDecodeRounding"):
        n = 3 if k == "DecodeRegExtend" else 2
        enum[k] = [both(k,const(i,n)) for i in range(2**n)]
    check(c.invoke("undefined_SRType",()) == "SRType_LSL","wrong shift choice")
    for i in range(256):
        for u in (True,False):
            check(s.invoke("asl_Int",const(i,8),u) ==
                  c.invoke("asl_Int",const(i,8),u) == (i if u or i<128 else i-256),"signed byte")
    immediate={}
    for k in ("A32ExpandImm","T32ExpandImm"):
        immediate[k] = [both(k,byte[:7]+const(i,5)) for i in range(32)]
    immediate["VFPExpandImm"] = [both("VFPExpandImm",byte,n) for n in (16,32,64)]
    # No A64 support is inconsistent only when the A64 path actually
    # invokes UsingAArch32. An A32 caller still takes ReservedEncoding.
    for mask in range(16):
        s.aa64=c.aa64=mask
        check(s.invoke("HaveAArch64") == c.invoke("HaveAArch64",()) == bool(mask),
              "different A64 support")
        for arch in (False,True):
            s.a32=c.a32=arch
            name = "AdvSIMDExpandImm"+("1" if arch else "0" if mask else "blocked")
            bank = [both("AdvSIMDExpandImm", const(op,1),const(cm,4),byte)
                    for op in range(2) for cm in range(16)]
            traps = [(i,a) for i,(a,_) in enumerate(bank) if isinstance(a,str)]
            check(traps == ([(31,"reserved")] if arch else [] if mask else [(31,"assertion")]),
                  "different AdvSIMD exits")
            check(bank == immediate.setdefault(name,bank),"unexpected AA64EL dependency")
    for k,n in (("A32ExpandImm",32),("T32ExpandImm",32),("VFPExpandImm",None)):
        for i,(v,_) in enumerate(immediate[k]):
            check(isinstance(v,tuple) and len(v) == (n or 16<<i),"bad immediate width")
    for i in range(4):
        fpcr=tuple(range(2,24))+const(i,2)+tuple(range(26,66))
        s.fpcr=c.fpcr=fpcr
        q=c.invoke("FPRoundingMode", c.invoke("FPCR_read",()))
        check(q==enum["FPDecodeRounding"][i][1],"wrong C rounding")
        for flags in range(128):
            s.impdef=flags
            check(s.invoke("FPRoundingMode",s.invoke("FPCR_read"))==q,"wrong source rounding")
    return enum,immediate
