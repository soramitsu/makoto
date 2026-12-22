"""Two readers for the single-loop SVE integer transfers."""
import ast
import re

from inner_effects_reader import Reader, dest, parse
from open_operands import check

E = ("lane",)
PREV = ("previous",)
VL = ("arg",0)
START = "CheckSVEEnabled(); "
LOOP = "foreach (e from 0 to (elements - 1) by 1 in inc) { "
PURE = set(("Elem_read Elem_set DIV MOD SignedSat UnsignedSat SatQ Sat SInt UInt "
            "asl_Int Zeros Ones Abs Min Max LSL LSR ASR EOR not_vec").split())
READS = {"Z_read","P_read","X_read"}
SYMBOLS = {ast.Div:"/",ast.Add:"+",ast.Sub:"-",ast.Mult:"*",ast.RShift:">>",ast.LShift:"<<",
           ast.BitAnd:"&",ast.BitOr:"|"}


PURE.update(("Extend CountLeadingSignBits CountLeadingZeroBits BitCount BitReverse Reverse Real "
             "RoundTowardsZero PolynomialMult ZeroExtend IsZeroBit ActivePredicateElement AnyActiveElement IsEven not_bool ShiftSat negate").split())


class Need(Exception):
    pass


def choose(history,decisions,x):
    history.append(("test",x))
    if x not in decisions:
        raise Need(x)
    return decisions[x]


def explore(f,decisions=None):
    decisions = decisions or {}
    try:
        return ("done",f(decisions))
    except Need as query:
        key, = query.args
        check(len(decisions)<7,"branch budget")
        return ("if",key,explore(f,decisions|{key:True}),explore(f,decisions|{key:False}))


def statements(text):
    depth = first = 0
    for i,c in enumerate(text):
        depth += int(c=="{")-int(c=="}")
        check(depth>=0,"unexpected close")
        if c==";" and not depth:
            yield text[first:i].strip()
            first = i+1
    check(not depth,"unclosed body")
    yield text[first:].strip()


def branch(text):
    yes,sep,rest = text.partition(" then { ")
    check(sep,"missing then arm")
    n = 1
    for i,c in enumerate(rest):
        n += int(c=="{")-int(c=="}")
        if n==0:
            left,right = rest[:i].strip(),rest[i+1:].strip()
            check(not right or right.startswith("else "),"unexpected else arm")
            right = right.removeprefix("else ")
            if right.startswith("{"):
                check(right.endswith("}"),"else syntax")
                right = right[1:-1].strip()
            return yes[3:],left,right
    raise ValueError("unterminated branch")


class Sail:
    def __init__(self,params,decisions):
        self.decisions = decisions
        self.bindings = {name:("arg",i) for i,(name,*_) in enumerate(params)}
        self.history = []
        self.names = set(self.bindings)

    def expression(self,text):
        # Only the expression grammar below is accepted. A Sail inclusive
        # slice is represented by an AST slice, never evaluated by Python.
        if text.startswith("if "):
            q,sep,alts = text[3:].partition(" then ")
            a,els,b = alts.partition(" else ")
            check(sep and els,"inline branch")
            text = a if choose(self.history,self.decisions,self.expression(q)) else b
        term = ast.parse(text.replace(" .. "," : "),mode="eval")
        return self.expr(term.body)

    def expr(self,t):
        if isinstance(t,ast.Constant) and type(t.value)==int:
            return t.value
        if isinstance(t,ast.Name):
            check(t.id in self.bindings,"unbound Sail value "+t.id)
            return self.bindings[t.id]
        if isinstance(t,ast.Compare) and len(t.ops)==1:
            op = {ast.GtE:">=",ast.Lt:"<",ast.Eq:"=="}[type(t.ops[0])]
            return op,self.expr(t.left),self.expr(t.comparators[0])
        if isinstance(t,ast.Call):
            check(isinstance(t.func,ast.Name) and not t.keywords,"indirect call")
            k = t.func.id
            check(k in PURE | READS,"unhandled Sail call "+k)
            node = (k,*(self.expr(x) for x in t.args))
            if k in READS:
                self.history.append(node)
            return node
        if isinstance(t,ast.BinOp) and type(t.op) in SYMBOLS:
            return SYMBOLS[type(t.op)],self.expr(t.left),self.expr(t.right)
        if isinstance(t,ast.Subscript):
            s = t.slice
            check(isinstance(s,ast.Slice) and s.step is None,"unexpected selection")
            return "slice",self.expr(t.value),self.expr(s.lower),self.expr(s.upper)
        raise ValueError("unsupported Sail expression "+ast.dump(t)[:120])

    def statement(self,l):
        if l=="()":
            return
        if l.startswith("if "):
            q,a,b = branch(l)
            text = a if choose(self.history,self.decisions,self.expression(q)) else b
            if text:
                for item in statements(text):
                    self.statement(item)
            return
        name,sep,text = l.partition(" = ")
        check(sep,"expected binding "+l)
        if name=="result":
            key = name
            check(text.startswith("Elem_set("),"non-element update")
        elif re.fullmatch(r"(?:res|element[12]?|shift)(?: : int)?",name):
            key = name.split()[0]
            if text=="undefined":
                self.bindings.pop(key,None)
                return
        elif name=="result : bits('VL)":
            key = "result"
            check(key not in self.bindings,"duplicate accumulator")
        elif name=="let (__tup_0 : bits('esize), _)":
            key = "__tup_0"
            check(text.startswith("SatQ("),"wrong tuple producer")
        else:
            pat = re.fullmatch(r"let '?(\w+)(?: : bits\((?:2 \* )?'?\w+\))?",name)
            check(pat,"unexpected Sail binding "+l)
            key = pat[1]
            check(key not in self.names or (key=="VL" and text=="VL"),"rebound parameter")
        if key=="result" and text=="undefined":
            value = ("undefined",VL)
        else:
            value = self.expression(text)
        self.bindings[key] = value

    def project(self,s):
        head,sep,body = s.partition(LOOP)
        check(sep and head.startswith(START) and head.endswith("; "),"unexpected Sail loop")
        for stmt in head[len(START):-2].split("; "):
            self.statement(stmt)
        init = self.bindings["result"]
        n = self.bindings["elements"]
        self.bindings.update(e=E,result=PREV)
        loop,sep,tail = body.rpartition(" }; ")
        check(sep,"missing loop exit")
        for stmt in statements(loop):
            self.statement(stmt)
        check(tail.endswith(" = result") and tail.startswith("Z_set("),"unexpected Sail write")
        write = re.fullmatch(r"Z_set\((\w+), VL\) = result",tail)
        check(write,"bad final write")
        return (tuple(self.history),init,n,self.bindings['result'],self.bindings[write[1]],VL)


def source(body,pattern,params):
    check(pattern=="("+", ".join(p[0] for p in params)+")","Sail formals")
    return explore(lambda d:Sail(params,d).project(" ".join(body.split())))


OPS = dict(lt="<",eq_int="==",to_real="Real",div_real="/",not_bits="not_vec",
           zero_extend="ZeroExtend",vector_subrange_lbits="slice",ediv_int="DIV",emod_int="MOD",mult_int="*",add_int="+",sub_int="-",
           add_sbits="+",sub_sbits="-",add_bits_int="+",sub_bits_int="-",
           neg_int="negate",gteq=">=",sail_signed="SInt",sail_unsigned="UInt",abs_int="Abs",
           shl_int="<<",shr_int=">>",z_shr_int_general=">>",z_shl_int_general="<<",
           zinteger_subrange="slice",min_int="Min",max_int="Max",
           shiftl="LSL",shiftr="LSR",arith_shiftr="ASR",
           xor_sbits="EOR",or_sbits="|",and_sbits="&",not_sbits="not_vec",
           **{"UNDEFINED:lbits":"undefined","not":"not_bool"})


class Generated(Reader):
    def __init__(self,ins,args,failed,decisions):
        self.decisions = decisions
        super().__init__(ins,args,failed,False,False)
        self.env = {name:("arg",i) for i,(_,name) in enumerate(args)}
        self.narrow = []

    def expr(self,e):
        result = super().expr(e)
        if e[0] in ("+","-"):
            self.narrow.append(result)
        return result

    def call(self,k,a):
        if k=="CONVERT_OF:lbits:fbits" and len(a)==3 and a[2]=="true":
            if a[0][0]=="IsZeroBit" and a[1]==1:
                return a[0]
            if a[0][0]=="Elem_read" and a[0][3]==a[1]:
                return a[0]
        if k in ("zCheckSVEEnabled","zZ_set"):
            return super().call(k,a)
        if k in ("zZ_read","zX_read","zP_read"):
            node = (k[1:],*a)
            self.events.append(node)
            return node
        if k=="zSatQ":
            return ("SatQ",*a),("ignored",*a)
        if k.startswith("z") and k[1:] in PURE:
            return (k[1:],*a)
        if k in OPS:
            return (OPS[k],*a)
        if k=="CONVERT_OF:mach_int:sail_int":
            self.narrow.append(a[0])
        if k in ("INT64_C","UINT64_C","COPY:sail_int","z__id",
                 "CONVERT_OF:mach_int:sail_int","CONVERT_OF:sail_int:mach_int",
                 "CONVERT_OF:lbits:sbits","CONVERT_OF:sbits:lbits",
                 "CONVERT_OF:fbits:lbits","CONVERT_OF:lbits:fbits"):
            return super().call(k,a)
        raise ValueError("unhandled emitted operation "+k)

    def loop(self,at):
        back = self.stop
        body = self.ins[at+3:back]
        writes = {dest(s) for s in body}-{None}
        cells = {dest(s) for s in body if s[0]=="eval" and s[1][:2]==("call","zElem_set")}
        check(len(cells)==1 and self.env["ze"]==0,"accumulator or loop initializer")
        acc, = cells
        initial = self.env[acc]
        # Installation of the induction hypothesis invalidates every other
        # temporary written anywhere in the loop, including untaken arms.
        for k in writes:
            self.env[k] = None
        self.env.update({"ze":E,acc:PREV})
        test = self.ins[at]
        check(test[0]=="test" and test[2]==at+3 and
              self.ins[at+1]==("jump",back+1) and self.ins[at+2]==("jump",at+3),
              "loop head")
        q = self.expr(test[1])
        check(q[:2]==(">",E) and q[2][0]=="-" and q[2][2]==1,"loop bound")
        bound = q[2][1]
        check(self.walk(at+3,back) is None and self.env["ze"]==("+",E,1),"loop advance")
        step = self.env[acc]
        for k in writes:
            self.env[k] = None
        self.env[acc] = ("fold",initial,bound,step)
        return back+1


    def walk(self,pc,end):
        while pc < end:
            if pc==self.start:
                pc = self.loop(pc)
                continue
            op,*args = self.ins[pc]
            self.n += 1
            pc += 1
            if op=="declare":
                self.env[args[0]] = None
            elif op=="assign":
                self.store(args[0],self.expr(args[1]))
            elif op=="eval":
                check(self.expr(args[0])=="UNIT","discarded value")
            elif op=="test":
                q = self.expr(args[0])
                if q=="have_exception":
                    self.events.append(("test",q))
                    flag = self.failed
                else:
                    flag = choose(self.events,self.decisions,q)
                check(pc<=args[1]<=end,"invalid conditional edge")
                if not flag:
                    pc = args[1]
            elif op=="jump":
                check(pc<=args[0]<=end,"invalid forward edge")
                pc = args[0]
            elif op=="return":
                check(end==len(self.ins) and self.expr(args[0])=="UNIT","invalid return")
                return self.events
            else:
                raise ValueError("unexpected statement "+op)
        return None


def generated(key,text,params):
    typ,args,ins = parse(key,text)
    check(typ=="unit" and [(c,n) for _,n,_,c in params]==list(args),"C formals")
    start = [("zCheckSVEEnabled","UNIT"),("test","have_exception")]
    failure = Generated(ins,args,True,{})
    check(failure.walk(0,len(ins))==start,"exception exit")
    narrow = []
    cost = [len(ins),failure.n,0]
    def path(decisions):
        r = Generated(ins,args,False,decisions)
        trace = r.walk(0,len(ins))
        check(trace and trace[:2]==start,"C access")
        write = trace[-1]
        check(write[0]=="zZ_set" and len(write)==4 and write[3][0]=="fold","C destination")
        narrow.extend(r.narrow)
        cost[1] += r.n
        cost[2] += 1
        return (tuple(trace[2:-1]),*write[3][1:],write[1],write[2])
    return explore(path),cost,narrow
