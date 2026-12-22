"""Source templates and a symbolic execution reader for the SVE count family."""
import re
from execution_helpers_paths import HelperReader, flatten
from open_operands import check

MODES = ("count","add","sub","qadd","qsub","zadd","zsub","zqadd","zqsub","pred")
COUNT = "let 'count = DecodePredCount(pat, esize);"
START = "CheckSVEEnabled();"
PTRUE = """
    let 'VL = VL;
    let 'PL = DIV(VL, 8);
    let 'elements = DIV(VL, esize);
    let 'count = DecodePredCount(pat, esize);
    result : bits('PL) = undefined;
    let 'psize = DIV(esize, 8);
    foreach (e from 0 to (elements - 1) by 1 in inc) {
        let pbit : bits(1) = if e < count then 0b1 else 0b0;
        result = Elem_set(result, e, psize, ZeroExtend(pbit, psize))
    };
    if setflags then {
        (PSTATE.N @ PSTATE.Z @ PSTATE.C @ PSTATE.V) = PredTest(result, result, esize)
    };
    P_set(d, PL) = result"""
VECTOR = """
    let 'VL = VL;
    let 'elements = DIV(VL, esize);
    let 'count = DecodePredCount(pat, esize);
    let operand1 : bits('VL) = Z_read(dn, VL);
    result : bits('VL) = undefined;
    foreach (e from 0 to (elements - 1) by 1 in inc) {
        BODY
    };
    Z_set(dn, VL) = result"""
ZQ = """
    let 'element1 = asl_Int(Elem_read(operand1, e, esize), is_unsigned);
    let (__tup_0 : bits('esize), _) = SatQ(element1 OP count * imm, esize, is_unsigned);
    result = Elem_set(result, e, esize, __tup_0)"""
Z = "result = Elem_set(result, e, esize, Elem_read(operand1, e, esize) OP count * imm)"
Q = """
    let operand1 : bits('ssize) = X_read(dn, ssize);
    result : bits('ssize) = undefined;
    let 'element1 = asl_Int(operand1, is_unsigned);
    let (__tup_0 : bits('ssize), _) =
      SatQ(element1 OP count * imm, ssize, is_unsigned)
    in { result = __tup_0 };
    X_set(dn, 64) = Extend(result, 64, is_unsigned)"""
R = """
    let 'VL = VL;
    let operand1 : bits(64) = X_read(dn, 64);
    X_set(dn, 64) = operand1 OP count * imm"""


def source(mode):
    if mode == "count":
        core = COUNT+" X_set(d, 64) = (count * imm)[63 .. 0]"
    elif mode == "pred":
        core = PTRUE
    elif mode.startswith("z"):
        core = VECTOR.replace("BODY",ZQ if "q" in mode else Z)
    else:
        core = COUNT+(Q if "q" in mode else R)
    return " ".join((START+" "+core.replace("OP","+" if mode.endswith("add") else "-")).split())


def sail(text):
    matches = [k for k in MODES if source(k) == " ".join(text.split())]
    check(len(matches) == 1,"unsupported Sail execution body")
    return matches[0]


def parse(key,text):
    rd = HelperReader(text,True)
    typ,name,params = rd.c_head()
    check(name == key and len({n for _,n in params}) == len(params),"wrong C header")
    ins = flatten(rd.block())
    check(rd.peek()=="<end>","unconsumed C syntax")
    return typ,params,ins


def dest(st):
    if st[0] in ("assign","declare"):
        return st[1].split(".")[0]
    if st[0] == "eval" and st[1][0] == "call":
        args = st[1][2]
        if args and args[0][0] == "ref":
            return args[0][1]
    return None


# For a loop, erase every cell written in the body and restore exactly
# two induction variables, index and live result. The body must read no
# other loop-carried value. The loop exit may read neither a body-local
# temporary nor the counter. All other edges go forward.
class Reader:
    def __init__(self,ins,params,failed,less,flags):
        self.ins = ins
        self.env = {n:n for _,n in params}
        self.events = []
        self.failed,self.less,self.flags = failed,less,flags
        self.n = 0
        back = [(i,s[1]) for i,s in enumerate(ins) if s[0] == "jump" and s[1] < i]
        check(len(back) <= 1,"nested loop")
        self.stop,self.start = back[0] if back else (-1,-1)

    def store(self,k,v):
        if k.startswith("zPSTATE."):
            self.events.append((k,v))
            return
        if ".ztup" in k:
            base,j = k.split(".ztup")
            a = list(self.env[base] or (None,None))
            a[int(j)] = v
            self.env[base] = tuple(a)
        else:
            check(k in self.env or re.fullmatch(r"zghz3\d+",k),"unknown destination "+k)
            self.env[k] = v

    def expr(self,e):
        op,*xs = e
        if op == "var":
            k, = xs
            if k in ("UNIT","UINT64_MAX","true","have_exception"):
                return k
            if ".ztup" in k:
                base,j = k.split(".ztup")
                a = self.env[base][int(j)]
            else:
                a = self.env.get(k)
            check(a is not None,"uninitialized read "+k)
            return a
        if op == "lit":
            return int(xs[0],0)
        if op in ("+",">","-",">>","&"):
            return op,self.expr(xs[0]),self.expr(xs[1])
        check(op=="call","unexpected operation "+op)
        key,params = xs
        dst = params[0][1] if params and params[0][0]=="ref" else None
        args = tuple(self.expr(a) for a in params[1 if dst else 0:])
        if key.startswith(("RECREATE:","CREATE:","KILL:")):
            check(dst and not args,"bad storage arguments")
            self.store(dst,None)
            return "UNIT"
        result = self.call(key,args)
        if dst:
            self.store(dst,result)
            return "UNIT"
        return result

    def call(self,k,a):
        if k in ("INT64_C","UINT64_C","COPY:sail_int","z__id",
                 "CONVERT_OF:mach_int:sail_int","CONVERT_OF:sail_int:mach_int"):
            v, = a
            return v
        if k in ("CONVERT_OF:lbits:sbits","CONVERT_OF:sbits:lbits",
                 "CONVERT_OF:fbits:lbits","CONVERT_OF:fbits:sbits"):
            v,d = a
            check(d=="true","unexpected bit order")
            return v
        if k in ("CONVERT_OF:lbits:fbits","CONVERT_OF:sbits:fbits"):
            v,n,d = a
            check(d=="true","unexpected bit order")
            return ("width",n,v)
        if k in ("zCheckSVEEnabled","zX_set","zZ_set","zP_set"):
            self.events.append((k,*a))
            return "UNIT"
        if k == "zSatQ":
            return (k,*a),("saturated",*a)
        check(k in ("zX_read","zZ_read","zinteger_subrange","zDecodePredCount","zExtend",
                    "UNDEFINED:lbits","zElem_read","zElem_set","zPredTest","zasl_Int",
                    "zero_extend","add_int","sub_int","lt","ediv_int","mult_int",
                    "add_bits_int","sub_bits_int","safe_rshift"),"unknown call "+k)
        return (k,*a)

    def loop(self,at):
        back = self.stop
        loop = self.ins[at+3:back]
        writes = {dest(s) for s in loop}-{None}
        cells = [dest(s) for s in loop if s[0]=="eval" and s[1][:2]==("call","zElem_set")]
        check(len(cells)==1 and self.env["ze"]==0,"loop initializer")
        acc, = cells
        bound = ("ediv_int","zVL","zesizze")
        initial = self.env[acc]
        for k in writes:
            self.env[k] = None
        self.env.update({"ze":"index",acc:"previous"})
        test = self.ins[at]
        check(test[0]=="test" and test[2]==at+3 and
              self.expr(test[1]) == (">","index",("sub_int",bound,1)) and
              self.ins[at+1]==("jump",back+1) and self.ins[at+2]==("jump",at+3),
              "loop test or exit")
        check(self.walk(at+3,back) is None and self.env["ze"]==("+","index",1),"loop step")
        step = self.env[acc]
        for k in writes:
            self.env[k] = None
        self.env[acc] = ("fold",initial,bound,step)
        return back+1

    def walk(self,pc,end):
        while pc < end:
            if pc == self.start:
                pc = self.loop(pc)
                continue
            op,*args = self.ins[pc]
            self.n += 1
            pc += 1
            if op == "declare":
                self.env[args[0]] = None
            elif op == "assign":
                self.store(args[0],self.expr(args[1]))
            elif op == "eval":
                check(self.expr(args[0])=="UNIT","discarded result")
            elif op == "test":
                q = self.expr(args[0])
                self.events.append(("test",q))
                decisions = {"have_exception":self.failed,"zsetflags":self.flags,
                             ("lt","index",("zDecodePredCount","zpat","zesizze")):self.less}
                check(q in decisions,"unexpected test")
                if not decisions[q]:
                    pc = args[1]
            elif op == "jump":
                check(pc <= args[0] <= end,"bad jump")
                pc = args[0]
            elif op == "return":
                check(end==len(self.ins) and self.expr(args[0])=="UNIT","invalid return")
                return self.events
            else:
                raise ValueError("unexpected statement "+op)
        return None


def events(mode,failed,less,flags):
    result = [("zCheckSVEEnabled","UNIT"),("test","have_exception")]
    if failed:
        return result
    n = ("zDecodePredCount","zpat","zesizze")
    step = ("mult_int",n,"zimm")
    length = ("ediv_int","zVL","zesizze")
    if mode=="count":
        v = ("zinteger_subrange",step,63,0)
        return result+[("zX_set","zd",64,("width",64,v))]
    if mode=="pred":
        width = ("ediv_int","zesizze",8)
        pl = ("ediv_int","zVL",8)
        result.append(("test",("lt","index",n)))
        lane = ("zero_extend",("width",1,int(less)),width)
        update = ("zElem_set","previous","index",width,lane)
        value = ("fold",("UNDEFINED:lbits",pl),length,update)
        result.append(("test","zsetflags"))
        if flags:
            bits = ("zPredTest",value,value,"zesizze")
            mask = ("safe_rshift","UINT64_MAX",("-",64,1))
            for j,name in enumerate("NZCV"):
                result.append(("zPSTATE.z"+name,("&",mask,(">>",bits,3-j))))
        return result+[("zP_set","zd",pl,value)]
    typ = "add" if mode.endswith("add") else "sub"
    vec = mode.startswith("z")
    sat = "q" in mode
    if vec:
        width = "zesizze"
        x = ("zElem_read",("zZ_read","zdn","zVL"),"index",width)
    else:
        width = "zssizze" if sat else 64
        x = ("zX_read","zdn",width)
        if not sat:
            x = ("width",64,x)
    if sat:
        v = (typ+"_int",("zasl_Int",x,"zis_unsigned"),step)
        v = ("zSatQ",v,width,"zis_unsigned")
    else:
        v = (typ+"_bits_int",x,step)
    if vec:
        update = ("zElem_set","previous","index",width,v)
        return result+[("zZ_set","zdn","zVL",("fold",("UNDEFINED:lbits","zVL"),length,update))]
    if sat:
        v = ("zExtend",v,64,"zis_unsigned")
    return result+[("zX_set","zdn",64,("width",64,v))]


def generated(key,raw,params):
    typ,args,ins = parse(key,raw)
    check(typ=="unit" and [(c,n) for _,n,_,c in params] == list(args),"different ABI")
    possible = set(MODES)
    n = 0
    for failed,less,flags in [(True,False,False)]+[(False,a,b) for a in (False,True) for b in (False,True)]:
        r = Reader(ins,args,failed,less,flags)
        trace = r.walk(0,len(ins))
        n += r.n
        possible = {m for m in possible if trace == events(m,failed,less,flags)}
        check(possible,"different C data flow "+key)
    check(len(possible)==1,"ambiguous projected operation")
    return possible.pop(),len(ins),n
