"""Primitive actions and branches in the Arm execution bodies."""
from collections import Counter
import re

from dispatch_formals import encode
from open_operands import check

UNOBSERVED = set("""
ABS ASR Abs Align BigEndianReverse DIV EOR LSL LSR MOD Max Min Real Replicate
SInt SignExtend UInt ZeroExtend bits constraint div negate not not_bool not_vec pow2
range vector Elem_set Elem_read Bit Zeros FPZero __UNKNOWN_bits
""".split())


class Graph:
    def __init__(self,alphabet,globals):
        self.alphabet = alphabet
        self.globals = globals
        self.nodes = [("return",)]
        self.callees = []
        self.choice = []

    def at(self,*ins):
        n = len(self.nodes)
        self.nodes.append(ins)
        return n

    def event(self,name,next):
        self.callees.append(name)
        return self.at("fire",name,next)

    def seq(self,xs,next):
        for x in reversed(xs):
            next = self.emit(x,next)
        return next

    def fork(self,yes,no):
        return yes if yes==no else self.at("ask",yes,no)


class Source(Graph):
    finite = None

    def values(self,q):
        op,*xs = q
        if op=="var" and xs[0] in ("d","VL","esize","nreg","imm"):
            return set(self.finite.get(xs[0],[]))
        if op=="lit":
            return {int(xs[0],0)}
        if op in ("==","<","*","&"):
            def test(x,y):
                if op=="==": return x==y
                if op=="<": return x<y
                if op=="*": return x*y
                return x and y
            left,right = map(self.values,xs)
            return {test(x,y) for x in left for y in right}
        return set()

    def bits(self,x):
        return (x[0]=="call" and x[1] in ("D_read","not_vec","ROR","Elem_read")) or (
            x[0] in ("&","|") and self.bits(x[1]))


    def write(self,name,next):
        k = ".".join(encode(x) for x in name.split("."))
        if k in ("zSCR","zRGSR_EL1","zFPSR"):
            k += ".zbits"
        return self.event("store "+k,next) if k in self.globals else next

    def emit(self,e,next):
        if not e:
            return next
        if isinstance(e[0],tuple):
            return self.seq(e,next)
        op,*a = e
        if op=="assign":
            name,x,let = a
            return self.emit(x,next if let else self.write(name,next))
        if op=="replace":
            lhs,v = a
            base = lhs
            while base[0] in ("slice","at"):
                base = base[1]
            check(base[0]=="var","source destination")
            return self.seq(a,self.write(base[1],next))
        if op=="flags":
            for name in reversed("NZCV"):
                next = self.write("PSTATE."+name,next)
            return self.emit(a[0],next)
        if op=="call":
            k,args = a
            if k=="X_read" and args==(("lit","31"),("lit","64")):
                return next
            if k in ("Mk_SPSR_hyp_Type","Mk_SPSR_svc_Type") and args[0][0:2]==("call","__UNKNOWN_bits"):
                return self.seq(args,next)
            if k=="throw":
                check(args[0][0]=="call" and args[0][1] in ("Error_Undefined","Error_Unpredictable"),
                      "unexpected throw")
                return self.emit(args[0],self.at("fault"))
            if k=="return":
                return self.seq(args,0)
            callee = "assert" if k=="assert" else encode(k)
            if callee in self.alphabet:
                next = self.event(callee,next)
            return self.seq(args,next)
        if op=="if":
            q,x,y = a
            if self.finite is not None and q in GUARDS:
                value = self.values(q)
                if len(value)==1:
                    self.folds.append((q,tuple(value)[0]))
                    return self.emit(x if True in value else y,next)
            return self.emit(q,self.fork(self.emit(x,next),self.emit(y,next)))
        if op in ("|","&"):
            if self.bits(a[1]):
                return self.seq(a,next)
            yes = self.emit(a[1],next)
            return self.emit(a[0],self.fork(yes,next) if op=="&" else self.fork(next,yes))
        if op in ("match","case"):
            q,arms = a
            stop = self.emit(arms[-1][1],next)
            for pat,x in reversed(arms[:-1]):
                stop = self.fork(self.emit(x,next),stop)
            return self.emit(q,stop)
        if op=="each":
            k,lo,hi,step,direction,body = a
            head = self.at("loop")
            code = self.emit(body,head)
            self.nodes[head] = ("ask",code,next)
            return self.seq([lo,hi,step],head)
        if op=="while":
            q,body = a
            head = self.at("loop")
            begin = self.emit(q,head)
            self.nodes[head] = ("ask",self.emit(body,begin),next)
            return begin
        if op=="tuple" and a and (not a[0] or isinstance(a[0][0],str) and
                a[0][0] not in ("var","lit","call","slice","pack","at")) and len(a)==3:
            return self.seq(a[1:],next)
        return self.seq([x for x in a if isinstance(x,tuple)],next)

    def run(self,tree):
        self.folds = []
        self.start = self.emit(tree,0)
        return self


class Target(Graph):
    def __init__(self,alphabet,globals):
        super().__init__(alphabet,globals)
        self.labels = {}
        self.edges = {}

    def emit(self,e,next):
        op,*a = e
        if op=="declare":
            return next
        if op=="label":
            name, = a
            check(name not in self.labels,"repeated label")
            self.labels[name] = next
            return next
        if op=="goto":
            j = self.at("jump",a[0])
            self.edges[j] = a[0]
            return j
        if op=="return":
            return self.emit(a[0],0)
        if op=="if":
            q,x,y = a
            yes,no = self.seq(x,next),self.seq(y,next)
            if q==("var","have_exception"):
                return self.at("pending",yes,no)
            # In the generated loop a true condition transfers out of the loop.
            if x and x[0][0]=="goto" and x[0][1].startswith(("for_end_","wend_","case_")):
                yes,no = no,yes
            return self.emit(q,self.fork(yes,no))
        if op=="assign":
            name,v,_ = a
            if name=="have_exception":
                check(v==("var","true"),"unknown pending update")
                return self.at("throw",next)
            if name in self.globals:
                next = self.event("store "+name,next)
            return self.emit(v,next)
        if op=="call":
            k,args = a
            if k=="sail_match_failure":
                return self.at("failure")
            if k=="sail_assert":
                k = "assert"
            if k in self.alphabet:
                next = self.event(k,next)
            if args and args[0][0]=="ref" and args[0][1] in self.globals:
                next = self.event("store "+args[0][1],next)
            return self.seq(args,next)
        return self.seq([x for x in a if isinstance(x,tuple)],next)

    def run(self,tree):
        self.start = self.seq(tree,self.at("fall"))
        for j,label in self.edges.items():
            self.nodes[j] = ("goto",self.labels[label])
        return self



def events(g):
    def link(n):
        left = len(g.nodes)
        while g.nodes[n][0]=="goto":
            n = g.nodes[n][1]
            left -= 1
            check(left>0,"empty cycle")
        return n
    todo = [link(g.start)]
    out = {}
    while todo:
        n = todo.pop()
        if n in out:
            continue
        op,*xs = g.nodes[n]
        if op=="fire":
            k,idx = xs
            dest = link(idx)
            t = g.nodes[dest]
            pending = t[0]=="pending"
            if pending:
                check(g.nodes[link(t[1])] == ("return",),"nonterminal pending")
                dest = link(t[2])
            out[n] = (k,pending),(dest,)
        elif op=="ask":
            out[n] = ("?",False),tuple(map(link,xs))
        elif op=="throw":
            check(g.nodes[link(xs[0])] == ("return",),"throw fallthrough")
            out[n] = ("fault",False),()
        else:
            check(op in ("fault","return"),"unexpected "+str((op,xs)))
            out[n] = (op,False),()
        todo.extend(out[n][1])
    return link(g.start),out


def normalize(linked,throwing):
    start,nodes = linked
    redirects = {}
    def resolve(n):
        while n in redirects:
            n = redirects[n]
        return n
    def act(k,v):
        return k,k in throwing if throwing!=None else v
    # Eliminate silent choices with equivalent futures, leaving genuine loops intact.
    while True:
        changed = False
        for n,((k,v),succ) in nodes.items():
            if k=="?" and n not in redirects:
                x,y = map(resolve,succ)
                if (x==y or nodes[x]==nodes[y]) and x!=n:
                    redirects[n] = x
                    changed = True
        if not changed:
            break
    renaming = {resolve(start):0}
    rows = []
    for _ in range(len(nodes)):
        if len(rows)==len(renaming):
            break
        n = list(renaming)[len(rows)]
        (k,v),kids = nodes[n]
        row = act(k,v)+tuple(renaming.setdefault(resolve(child),len(renaming)) for child in kids)
        rows.append(row)
    return tuple(rows)



GUARDS = {
    ("==",("var","d"),("lit","15")),
    ("==",("var","imm"),("lit","0")),
    ("<",("var","esize"),("lit","128")),
    ("<",("var","VL"),("*",("var","esize"),("lit","2"))),
    ("<",("var","VL"),("*",("var","esize"),("lit","4"))),
    ("&",("&",("==",("var","nreg"),("lit","4")),("==",("var","esize"),("lit","64"))),
        ("==",("var","VL"),("lit","128"))),
}
