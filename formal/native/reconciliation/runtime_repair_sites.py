"""Bound the lengths and counts passed to fixed-width runtime helpers by the generated C.

This is an analysis script, not a proof. It parses the pinned `armv9.c`, writes every vector
length as a polynomial over parameters and multiply assigned variables, and computes the finite
sets of values those can take over the whole program. Branch conditions are ignored, so a bound
covers paths that cannot run. Trusted simplifications: a variable assigned several times keeps
one value within one length expression, and scratch zeroing by RECREATE is not an assignment.
A site whose bound misses the helper precondition must name the Sail guard that excludes it.
"""
from collections import Counter, defaultdict
import itertools
import re
import sys

FN = re.compile(r"^(\w[^\n;]*?\b(\w+)\(([^\n]*)\))\n\{\n(.*?)^\}",re.M|re.S)
SELF = re.compile(r"\(\*\(&(\w+)\)\)")
ARROW = re.compile(r"&\(\(&(\w+)\)->(\w+)\)")
CALL = re.compile(r"\b(z\w+)\(")
ASSIGN = re.compile(r"(?<![\w.>])(z\w+(?:\.\w+)*) (\+|-)?= ([^;]+);")
OUT = re.compile(r"(?:^|(?<=[\s{;]))(\w+(?:\(\w+(?:, \w+)?\))?)\(&(z\w+(?:\.\w+)*)(?:, ([^;]*))?\);")
LABEL = re.compile(r"^\s*(\w+): ;")
GOTO = re.compile(r"\bgoto (\w+);")
NAME = re.compile(r"z\w+(?:\.\w+)*")
CAP, ROUNDS, PRODUCT = 600, 40, 300000
SAME = {"COPY(lbits)","CONVERT_OF(lbits, sbits)","not_bits","and_bits","or_bits","xor_bits",
        "add_bits","sub_bits","add_bits_int","sub_bits_int","shiftl","shiftr","arith_shiftr",
        "update_lbits","vector_update_subrange_lbits"}
# GMP output of a small vector. Its sites are bounded where possible and otherwise only listed.
MIXED = "CONVERT_OF(lbits, sbits)"
BITWISE = ("xor_sbits","or_sbits","and_sbits","eq_sbits","neq_sbits")
ARITH = ("not_sbits","add_sbits","sub_sbits")
APPEND = ("append_ss","append_fs","append_sf")

# Exact Sail text that restricts the operands on the path to a site the bounds do not settle.
FP = ["assert(N == 16 | N == 32 | N == 64);",
      "let 'E = if N == 16 then 5 else if N == 32 then 8 else 11;"]
NARROW = ["assert('N == 16 | 'N == 32 | 'N == 64);"]
PAC = ["assert(constraint((0 <= 56 - 'bottom_PAC_bit - 1 & 56 - 'bottom_PAC_bit - 1 < 64)));",
       "assert(constraint((0 <= 64 - 'bottom_PAC_bit - 1 & 64 - 'bottom_PAC_bit - 1 < 64)));"]
MASKS = ["assert(M >= (1 << len));","assert(constraint('esize * div('M, 'esize) == 'M));"]
GUARDS = {
    **{k:(k,FP) for k in ("FPInfinity","FPMaxNormal","FPZero","FPOne","FPTwo","FPThree",
        "FPOnePointFive","FPPointFive","FPDefaultNaN__1","VFPExpandImm")},
    "FPRoundBase__1":("FPRoundBase__1",[FP[0],"assert(constraint('N - ('E + 'F + 1) >= 0));"]),
    "FPRoundIntN":("FPRoundIntN",["assert('N == 32 | 'N == 64);"]),
    "FPRecpX":("FPRecpX",NARROW),
    "FPConvertNaN":("FPConvertNaN",["assert(M == 16 | M == 32 | M == 64);","match M {"]),
    "FPRecipEstimate":("FPRecipEstimate",NARROW),
    "FPRSqrtEstimate":("FPRSqrtEstimate",NARROW),
    "Strip":("Strip",PAC),
    "Auth":("Auth",PAC),
    "AddPAC":("AddPAC",PAC+["assert(constraint((0 <= 'bottom_PAC_bit & 'bottom_PAC_bit <= 54)));"]),
    "StageOA":("StageOA",["assert(constraint((0 <= 'ia_msb & 'ia_msb <= 55)));"]),
    "AArch64_LeafBase":("AArch64_LeafBase",
        ["assert(constraint((0 <= 'leafsize & 'leafsize <= 47 & 47 < 'N)));"]),
    **{k:(k,["assert(constraint(56 >= 'msb - 'lsb + 1 + 'descsizelog2));"]) for k in
       ("AArch64_S1SLTTEntryAddress","AArch64_S2SLTTEntryAddress","AArch64_TTEntryAddress")},
    "AArch32_S1WalkLD":("AArch32_S1WalkLD",["assert(constraint((0 <= 'baselsb & 'baselsb <= 39)));",
        "assert(constraint((0 <= 'indexlsb & 'indexlsb <= 'indexmsb & 'indexmsb < 32)));",
        "assert(constraint((0 <= 'indexlsb & 'indexlsb <= 39)));"]),
    "AArch32_S2Walk":("AArch32_S2Walk",["assert(constraint((0 <= 'baselsb & 'baselsb <= 39)));",
        "assert(constraint(40 >= 'indexmsb - 'indexlsb + 1 + 3));",
        "assert(constraint((0 <= 'indexlsb & 'indexlsb <= 39)));"]),
    "execute_aarch32_instrs_CRC32_Op_A_txt":("execute_aarch32_instrs_CRC32_Op_A_txt",
        ["assert(constraint('size - 1 < 32));"]),
    "execute_aarch64_instrs_integer_bitfield":("DecodeBitMasks",MASKS),
    "execute_aarch64_instrs_integer_logical_immediate":("DecodeBitMasks",MASKS),
}


def check(ok,message):
    if not ok:
        raise ValueError(message)


def split(s):
    out,depth,cur = [],0,""
    for c in s:
        depth += (c in "([{")-(c in ")]}")
        if c=="," and not depth:
            out.append(cur.strip())
            cur = ""
        else:
            cur += c
    return out+([cur.strip()] if cur.strip() else [])


def close(s,i):
    depth = 0
    while True:
        depth += (s[i]=="(")-(s[i]==")")
        if not depth:
            return i
        i += 1


# Polynomials map sorted tuples of atoms to nonzero coefficients. None is an unknown value.
def const(n):
    return {():n} if n else {}


def atom(x):
    return {(x,):1}


def add(a,b,s=1):
    if a is None or b is None:
        return None
    r = dict(a)
    for k,v in b.items():
        r[k] = r.get(k,0)+s*v
        if not r[k]:
            del r[k]
    return r


def mul(a,b):
    if a is None or b is None:
        return None
    r = {}
    for k,v in a.items():
        for q,w in b.items():
            z = tuple(sorted(k+q,key=repr))
            r[z] = r.get(z,0)+v*w
            if not r[z]:
                del r[z]
    return r


def constant(p):
    return p.get((),0) if p is not None and set(p)<={()} else None


def op(name,*ps):
    if any(p is None for p in ps):
        return None
    return atom(("op",name)+tuple(tuple(sorted(p.items(),key=repr)) for p in ps))


# Total extensions outside the C domain only widen the set of values considered.
EVALUATE = {
    "ediv_int":lambda a,b:(a//b if b>0 else -(a//-b)) if b else 0,
    "emod_int":lambda a,b:a%abs(b) if b else a,
    "max_int":max, "min_int":min,
    "shl_int":lambda a,b:a<<b if 0<=b<200 else 0,
    "shr_int":lambda a,b:a>>b if b>=0 else 0,
    "shl":lambda a,b:a<<b if 0<=b<64 else 10**9,
    "shr":lambda a,b:a>>b if b>=0 else 0,
    "pow2":lambda a:2**a if 0<=a<200 else 0}
CHOICE = {"uint","range"}


class Sites:
    def __init__(self,model):
        sys.setrecursionlimit(20000)
        self.src = model.decode()
        self.funcs = {m[2]:(m[3],ARROW.sub(r"&\1.\2",SELF.sub(r"&\1",m[4])))
                      for m in FN.finditer(self.src)}
        self.params = {}
        for f,(a,_) in self.funcs.items():
            parts = [re.match(r"(.*?)(\w+)(?:\[\])?$",p) for p in split(a) if p!="void"]
            self.params[f] = [(m[1].strip(),m[2]) for m in parts]
        self.calls = defaultdict(list)
        for f,(_,b) in self.funcs.items():
            for m in CALL.finditer(b):
                if m[1] in self.funcs:
                    self.calls[m[1]].append((f,m.end()))
        self.lives,self.tables,self.globals,self.memo,self.eqs = {},{},{},{},{}
        self.busy,self.values = set(),{}

    def live(self,f):
        """Lines a conservative walk reaches. Conditions and calls never stop it."""
        if f in self.lives:
            return self.lives[f]
        lines = self.funcs[f][1].split("\n")
        labels,stack,end = {},[],defaultdict(list)
        for i,l in enumerate(lines):
            m = LABEL.match(l)
            if m:
                labels[m[1]] = i
            for c in re.sub(r'"[^"]*"',"",l):
                if c=="{":
                    stack.append(i)
                elif c=="}":
                    end[stack.pop()].append(i)
        check(not stack,"unbalanced braces "+f)
        succ = []
        for i,l in enumerate(lines):
            t = l.strip()
            later = [j for j in end.get(i,[]) if j>i]
            if re.match(r"goto \w+;$",t):
                s = [labels[t[5:-1]]]
            elif t.startswith("return"):
                s = []
            elif t.startswith("} else {"):
                s = later or [i+1]
            else:
                s = [i+1]+[labels[g] for g in GOTO.findall(l)]
                if later and t!="{":
                    s += [later[0],later[0]+1]
            succ.append(s)
        seen,todo = {0},[0]
        while todo:
            for j in succ[todo.pop()]:
                if j<len(lines) and j not in seen:
                    seen.add(j)
                    todo.append(j)
        self.lives[f] = "\n".join(l for i,l in enumerate(lines) if i in seen)
        return self.lives[f]

    def defs(self,f):
        if f not in self.tables:
            d,b = defaultdict(list),self.live(f)
            for m in ASSIGN.finditer(b):
                d[m[1]].append(("top","") if m[2] else ("=",m[3]))
            for m in OUT.finditer(b):
                if not m[1].startswith(("RECREATE","CREATE(","KILL")):
                    d[m[2]].append((m[1],m[3] or ""))
            self.tables[f] = d
        return self.tables[f]

    def parameter(self,f,v):
        for t,n in self.params[f]:
            if n==v.split(".")[0]:
                return not t.endswith("*")
        return False

    def sources(self,f,v):
        """Assignments to a variable, and those to a structure that contains it."""
        ds = list(self.defs(f).get(v,[]))
        if "." in v:
            a,b = v.split(".",1)
            ds += [(o,e,b) for o,e in self.defs(f).get(a,[])]
        return ds

    def one(self,f,d,kind):
        o,e,field = (*d,None)[:3]
        if field is None:
            return self.expr(f,e,kind) if o=="=" else self.output(f,o,e,kind)
        if o=="=":
            if NAME.fullmatch(e):
                return self.var(f,e+"."+field,kind)
            m = CALL.match(e)
            if m and m[1] in self.funcs and close(e,m.end()-1)==len(e)-1:
                return self.result(m[1],kind,f,split(e[m.end():-1]),False,field)
            return None
        if o.startswith("COPY("):
            return self.var(f,split(e)[0]+"."+field,kind)
        return self.result(o,kind,f,split(e),True,field) if o in self.funcs else None

    def loop(self,f,v,ds):
        """The two assignments of a counted `foreach` loop."""
        if len(ds)!=2 or ds[1][0]!="=" or len(ds[1])!=2:
            return None
        m = re.fullmatch(r"\("+re.escape(v)+r" ([+-]) (\w+)\)",ds[1][1])
        bound = m and re.search(r"if \(\("+re.escape(v)+r" ([<>]) (\w+)\)\) goto for_end",self.live(f))
        step = m and constant(self.expr(f,m[2],"i"))
        if not bound or not step or step<0 or (m[1],bound[1]) not in (("+",">"),("-","<")):
            return None
        lo,hi = self.one(f,ds[0],"i"),self.expr(f,bound[2],"i")
        return op("range",add(hi,const(-step)),lo) if m[1]=="-" else op("range",lo,add(hi,const(step)))

    def var(self,f,v,kind):
        """Value (i) or vector length (l) of a variable of f."""
        key = (f,v,kind)
        if key in self.memo:
            return self.memo[key]
        if key in self.busy:
            return atom(("v",)+key)
        self.busy.add(key)
        ds = self.sources(f,v)
        if self.parameter(f,v):
            r = atom(("v" if ds else "p",)+key)
        elif not ds:
            r = None
            if "." not in v and not re.search(r"\b\w+ "+v+r";",self.funcs[f][1]):
                if v not in self.globals:
                    self.globals[v] = re.findall(r"(?<![\w.>])"+re.escape(v)+r" = ([^;]+);",self.src)
                if len(self.globals[v])==1:
                    r = self.expr(f,self.globals[v][0],kind)
        else:
            r = self.loop(f,v,ds) if kind=="i" else None
            if r is None:
                rs = []
                for d in ds:
                    q = self.one(f,d,kind)
                    if q!=atom(("v",)+key) and q not in rs:
                        rs.append(q)
                r = rs[0] if len(rs)==1 else atom(("v",)+key)
        self.busy.discard(key)
        self.memo[key] = r
        return r

    def substitute(self,p,replace):
        if p is None:
            return None
        r = {}
        for k,v in p.items():
            t = const(v)
            for a in k:
                t = mul(t,replace(a))
            r = add(r,t)
            if r is None:
                return None
        return r

    def result(self,g,kind,f,args,output,field=None):
        """Result of the generated function g at a call in f."""
        ps = self.params[g]
        if output:
            rv = ps[0][1]
        else:
            body = re.split(r"\n *end_block_exception_\d+: ;",self.funcs[g][1])[0]
            rets = set(re.findall(r"return (z\w+);",body))
            if len(rets)!=1:
                return None
            rv, = rets
        def replace(a):
            if a[0]=="p" and a[1]==g:
                r,*q = a[2].split(".",1)
                i = [n for _,n in ps].index(r)-output
                return self.expr(f,".".join([args[i],*q]),a[3])
            if a[0]=="op":
                return op(a[1],*[self.substitute(dict(x),replace) for x in a[2:]])
            return atom(a)
        return self.substitute(self.var(g,rv+("."+field if field else ""),kind),replace)

    def expr(self,f,e,kind):
        e = e.strip()
        while e.startswith("(") and close(e,0)==len(e)-1:
            e = e[1:-1].strip()
        m = re.fullmatch(r"U?INT64_C\((-?\w+)\)|(-?\d+)",e)
        if m:
            return const(int(m[1] or m[2],0)) if kind=="i" else None
        if NAME.fullmatch(e):
            return self.var(f,e,kind)
        m = re.match(r"(\w+(?:\(\w+(?:, \w+)?\))?)\(",e)
        if m and close(e,m.end()-1)==len(e)-1:
            g,args = m[1],split(e[m.end():-1])
            at = lambda i,k: self.expr(f,args[i],k)
            if kind=="i":
                if g=="CONVERT_OF(mach_int, sail_int)":
                    return at(0,"i")
                if g in ("shl_mach_int","shr_mach_int"):
                    return op(g[:3],at(0,"i"),at(1,"i"))
            elif g=="CONVERT_OF(sbits, lbits)" or g in ARITH+BITWISE[:3]:
                return at(0,"l")
            elif g=="CONVERT_OF(sbits, fbits)":
                return at(1,"i")
            elif g in APPEND:
                return add(*self.appended(f,g,args))
            return self.result(g,kind,f,args,False) if g in self.funcs else None
        if kind=="i":
            depth = 0
            for i in range(len(e)-1,0,-1):
                depth += (e[i]==")")-(e[i]=="(")
                if not depth and e[i] in "+-" and e[i-1]==" " and e[i+1]==" ":
                    return add(self.expr(f,e[:i],"i"),self.expr(f,e[i+1:],"i"),1 if e[i]=="+" else -1)
        return None

    def appended(self,f,g,args):
        if g=="append_ss":
            return self.expr(f,args[0],"l"),self.expr(f,args[1],"l")
        if g=="append_fs":
            return self.expr(f,args[1],"i"),self.expr(f,args[2],"l")
        return self.expr(f,args[0],"l"),self.expr(f,args[2],"i")

    def output(self,f,o,rest,kind):
        a = split(rest)
        at = lambda i,k: self.expr(f,a[i],k)
        if o=="top":
            return None
        if kind=="i":
            if o in ("CONVERT_OF(sail_int, mach_int)","COPY(sail_int)"):
                return at(0,"i")
            if o in ("add_int","sub_int"):
                return add(at(0,"i"),at(1,"i"),1 if o=="add_int" else -1)
            if o=="mult_int":
                return mul(at(0,"i"),at(1,"i"))
            if o=="neg_int":
                return add({},at(0,"i"),-1)
            if o=="length_lbits":
                return at(0,"l")
            if o=="sail_unsigned":
                return op("uint",at(0,"l"))
            if o in EVALUATE:
                return op(o,*[at(i,"i") for i in range(1 if o=="pow2" else 2)])
        else:
            if o in SAME:
                return at(0,"l")
            if o in ("zero_extend","sign_extend","sail_truncate","CONVERT_OF(lbits, fbits)"):
                return at(1,"i")
            if o in ("zeros","UNDEFINED(lbits)","get_slice_int"):
                return at(0,"i")
            if o=="append":
                return add(at(0,"l"),at(1,"l"))
            if o=="append_64":
                return add(at(0,"l"),const(64))
            if o=="vector_subrange_lbits":
                return add(add(at(1,"i"),at(2,"i"),-1),const(1))
            if o=="slice":
                return at(2,"i")
            if o=="set_slice":
                return at(2,"l")
            if o=="replicate_bits":
                return mul(at(0,"l"),at(1,"i"))
        return self.result(o,kind,f,a,True) if o in self.funcs else None

    def equations(self,a):
        if a not in self.eqs:
            r = []
            if a[0]=="op":
                r = [dict(x) for x in a[2:]]
            else:
                _,f,v,kind = a
                if self.parameter(f,v):
                    base,*q = v.split(".",1)
                    i = [n for _,n in self.params[f]].index(base)
                    for g,pos in self.calls[f]:
                        b = self.funcs[g][1]
                        arg = split(b[pos:close(b,pos-1)])[i]
                        p = self.expr(g,".".join([arg,*q]),kind)
                        if p not in r:
                            r.append(p)
                if a[0]=="v":
                    for d in self.sources(f,v):
                        p = self.one(f,d,kind)
                        if p not in r:
                            r.append(p)
            self.eqs[a] = r
        return self.eqs[a]

    def solve(self,roots):
        order = {a:None for p in roots if p for k in p for a in k}
        todo = list(order)
        while todo:
            for p in self.equations(todo.pop()):
                for k in p or ():
                    for a in k:
                        if a not in order:
                            order[a] = None
                            todo.append(a)
        order = sorted(order,key=repr)
        self.values = {a:set() for a in order}
        rounds,changed = 0,True
        while changed:
            rounds,changed = rounds+1,False
            # Jacobi steps make the widened set independent of the order of the atoms.
            fresh = {}
            for a in order:
                if self.values[a] is None:
                    continue
                new = self.step(a)
                if new is not None and (len(new)>CAP or rounds>ROUNDS and new!=self.values[a]):
                    new = None
                if new!=self.values[a]:
                    fresh[a] = new
            self.values.update(fresh)
            changed = bool(fresh)
        return dict(atoms=len(order),rounds=rounds,unknown=sum(v is None for v in self.values.values()))

    def step(self,a):
        qs = self.equations(a)
        if a[0]=="op":
            if a[1] not in CHOICE:
                return set()
            xs = [self.set(p) for p in qs]
            if None in xs:
                return None
            if not all(xs):
                return set()
            if a[1]=="uint":
                return set(range(1<<max(xs[0]))) if 0<=max(xs[0])<=8 else None
            return set(range(min(xs[0]),max(xs[1])+1)) if max(xs[1])-min(xs[0])<CAP else None
        new = set()
        for p in qs:
            s = self.set(p)
            if s is None:
                return None
            new |= s
        return new if qs else None

    def quantities(self,p,found):
        if p is None:
            return False
        for k in p:
            for a in k:
                if a[0]=="op" and a[1] not in CHOICE:
                    if not all(self.quantities(dict(x),found) for x in a[2:]):
                        return False
                else:
                    found.add(a)
        return True

    def evaluate(self,p,env):
        total = 0
        for k,v in p.items():
            for a in k:
                v *= env[a] if a in env else EVALUATE[a[1]](*[self.evaluate(dict(x),env) for x in a[2:]])
            total += v
        return total

    def joint(self,ps):
        """All values of a tuple of polynomials, evaluated on common assignments."""
        found = set()
        if not all(self.quantities(p,found) for p in ps):
            return None
        atoms = sorted(found,key=repr)
        sets,n = [self.values[a] for a in atoms],1
        for s in sets:
            if s is None:
                return None
            n *= len(s)
            if n>PRODUCT:
                return None
        return {tuple(self.evaluate(p,dict(zip(atoms,vs))) for p in ps)
                for vs in itertools.product(*sets)}

    def set(self,p):
        s = self.joint([p])
        return None if s is None or len(s)>CAP else {x for x, in s}


def within(name,t):
    """The precondition of the Lean theorem for each helper."""
    if name in APPEND:
        return 0<=t[0] and 0<=t[1]<64 and t[0]+t[1]<=64
    if name in BITWISE:
        return t[0]==t[1] and 0<=t[0]<=64
    if name in ARITH:
        return 1<=t[0]<=64 and all(x==t[0] for x in t)
    if name=="shl_mach_int":
        return 0<=t[1]<64 and 0<=t[0] and t[0]<<t[1]<1<<63
    if name=="shr_mach_int":
        return 0<=t[0]<64
    return 0<=t[0]<=64


def operands(s,name,f,args):
    if name in APPEND:
        return s.appended(f,name,args)
    if name=="shl_mach_int":
        return s.expr(f,args[0],"i"),s.expr(f,args[1],"i")
    if name=="shr_mach_int":
        return (s.expr(f,args[1],"i"),)
    if name=="CONVERT_OF(sbits, fbits)":
        return (s.expr(f,args[1],"i"),)
    if name=="CONVERT_OF(lbits, fbits)":
        return (s.expr(f,args[2],"i"),)
    if name=="CONVERT_OF(lbits, sbits)":
        return (s.expr(f,args[1],"l"),)
    return tuple(s.expr(f,x,"l") for x in args)


HELPERS = APPEND+ARITH+BITWISE+("shl_mach_int","shr_mach_int","CONVERT_OF(sbits, fbits)",
                               "CONVERT_OF(lbits, fbits)","CONVERT_OF(lbits, sbits)")


def updates(src):
    """Definitions of the third argument at every update_fbits call."""
    lines,kinds = src.split("\n"),Counter()
    for i,l in enumerate(lines):
        if "update_fbits(" not in l:
            continue
        m = re.fullmatch(r"\s*(\w+) = update_fbits\(\1, INT64_C\(0\), (\w+|UINT64_C\([01]\))\);",l)
        check(m and lines[i-1].strip()==m[1]+" = UINT64_C(0b0);","update operand or index "+l)
        if m[2].startswith("UINT64_C"):
            kinds["literal"] += 1
            continue
        found = (re.match(r"\s*"+m[2]+r" = (.*);",lines[j]) for j in range(i-1,i-60,-1))
        e = next(x for x in found if x)[1]
        if re.fullmatch(r"\(UINT64_C\(1\) & \(z[\w.]+ >> (?:INT64_C\(\d+\)|z\w+)\)\)",e):
            kinds["masked"] += 1
        else:
            m = re.fullmatch(r"(bitvector_access|zinteger_access)\(z\w+, z\w+\)",e)
            check(m,"update bit is not normalised "+e)
            kinds[m[1]] += 1
    body = FN.search(src,src.index("\nfbits zinteger_access(sail_int zi, sail_int zn)\n{"))
    check(body[2]=="zinteger_access" and
          re.findall(r"= (.*);\nend_function",body[4])==["(UINT64_C(1) & (zgaz3111.bits >> INT64_C(0)))"]
          and re.findall(r"return (\w+);",body[4])==["zcbz360"],"integer_access result")
    return dict(kinds)


def exceptional(s):
    """Every undefined_sbits result belongs to the return that follows an exception label."""
    count,producers = 0,set()
    for f,(_,b) in s.funcs.items():
        n = b.count("undefined_sbits()")
        if not n:
            continue
        tail = re.split(r"\nend_block_exception_\d+: ;\n",b)
        check(len(tail)==2 and tail[1].count("undefined_sbits()")==n,"ordinary undefined result "+f)
        check(re.fullmatch(r"\s*(?:return undefined_sbits\(\);|struct (\w+) (\w+) = \{[^{}]*\};\n"
                           r"\s*return \2;)\s*",tail[1]),"exception tail "+f)
        count += n
        producers.add(f)
    check(count==s.src.count("undefined_sbits()"),"uncounted undefined result")
    tested = Counter()
    for f in sorted(producers):
        raises = bool(re.search(r"goto end_block_exception_\d+;",s.live(f)))
        for g,pos in s.calls[f]:
            b = s.funcs[g][1]
            rest = b[b.index("\n",pos)+1:]
            follow = re.match(r"\s*(?:\}\s*)*if \(have_exception\) \{",rest)
            check(follow or not raises,f"unchecked exceptional result {f} in {g}")
            tested["checked" if follow else "cannotRaise"] += 1
    return dict(count=count,producers=len(producers),calls=dict(tested))


def ranges(ts):
    if ts is None:
        return None
    return [[min(x),max(x),len(set(x))] for x in zip(*sorted(ts))]


def collect(model):
    """Every helper call with its operand polynomials and the solved program."""
    s = Sites(model)
    rows = []
    for name in HELPERS:
        for f,(_,b) in s.funcs.items():
            for m in re.finditer(r"(?<!\w)"+re.escape(name)+r"\(",b):
                args = split(b[m.end():close(b,m.end()-1)])
                rows.append((name,f,operands(s,name,f,args)))
    stats = s.solve([p for r in rows for p in r[2]])
    rows = [(name,f,s.joint(ps)) for name,f,ps in rows]
    return dict(functions=len(s.funcs),solver=stats,updates=updates(s.src),undefined=exceptional(s)),rows


def settle(table,sail,within=within):
    """Compare each call with the helper precondition, naming the guard where the bound is too wide."""
    summary,rows = table
    source = {}
    counts,bounds = defaultdict(Counter),defaultdict(set)
    open_,unsettled = defaultdict(list),defaultdict(list)
    for name,f,ts in rows:
        if ts and all(within(name,t) for t in ts):
            counts[name]["bounded"] += 1
            bounds[name] |= ts
            continue
        if name==MIXED:
            counts[name]["unsettled"] += 1
            unsettled[f].append(ranges(ts))
            continue
        guard = GUARDS.get(f[1:])
        check(guard,f"unsettled operands {name} in {f} {ranges(ts)}")
        where,texts = guard
        if where not in source:
            found = re.findall(r"^function "+re.escape(where)+r"\b.*?^\}",sail,re.M|re.S)
            check(len(found)==1,"ambiguous Sail function "+where)
            source[where] = found[0]
        for t in texts:
            check(t in source[where],"changed guard "+where)
        counts[name]["guarded"] += 1
        open_[name,f].append(ranges(ts))
    used = {f[1:] for _,f in open_}
    check(used==set(GUARDS),"unused guards "+str(sorted(set(GUARDS)-used)))
    return summary|dict(
        helpers={n:dict(counts[n],domain=ranges(bounds[n]) if bounds[n] else None) for n in HELPERS},
        guarded=[dict(helper=n,function=f,ranges=r,sail=GUARDS[f[1:]][0],text=GUARDS[f[1:]][1])
                 for (n,f),r in sorted(open_.items())],
        unsettled=dict(helper=MIXED,functions=dict(sorted(unsettled.items()))))
