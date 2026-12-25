"""Random arithmetic claims: keep what the native checker proves, then execute it."""
import random
BITS={"u8":8,"u16":16,"u32":32,"u64":64,"i8":8,"i16":16,"i32":32,"i64":64}
def lim(t):
    n=BITS[t]; return (0,2**n-1) if t[0]=="u" else (-2**(n-1),2**(n-1)-1)
def table(r,t,k):
    lo,hi=lim(t); n=BITS[t]; m=(lo+hi)//2; p=r.randrange(1,n-1)
    core=[lo,lo+1,hi,hi-1,0,1,m,2**p,2**p-1]+([-1,-2**p] if lo<0 else [])
    out=list(dict.fromkeys(core)); r.shuffle(out)
    while len(out)<k: out.append(r.randint(lo,hi) if r.random()<.5 else max(lo,min(hi,r.randint(-20,40))))
    return out[:k]
class F:
    def __init__(s,r,name):
        s.r=r; s.name=name; s.t=r.choice(["u8","u16","u32","u64","u64","u8","i32","i64","i8"]); s.u=r.choice(["u8","u32","u64","i32","usize"])
        s.vars={"a":s.t,"b":s.t}; s.lines=[]; s.n=0
        s.arr=r.random()<.3
    def c(s,*xs): return s.r.choice(xs)
    def d(s): return s.c(0,0,0,1,-1,s.r.randrange(-3,9))
    def k(s,t):
        n=BITS[t]; lo,hi=lim(t); q=s.c(1,2,3,4,7,8,10,15,16,31,32,63,64,100,127,128,255,256,hi,hi//2,hi//2+1,2**s.r.randrange(n-1)); return min(q,hi)
    def sh(s,t): return s.r.randrange(BITS[t])
    def lit(s,x): return str(x) if x>=0 else f"({x})"
    def v(s,t=None):
        xs=[x for x,y in s.vars.items() if y==(t or s.t)]; return s.r.choice(xs) if xs else None
    def expr(s,depth=2):
        t=s.t; r=s.r; N=BITS[t]
        def go(d):
            if d==0 or r.random()<.2: return s.v() if r.random()<.75 else f"{s.k(t)}"
            o=r.randrange(15); x=go(d-1); y=go(d-1); k=s.k(t)
            if o<3: return f"({x} {s.c('+%','-%','*%')} {y})"
            if o<6: return f"({x} {s.c('&','|','^')} {y})"
            if o==6: return f"({x} >> {s.sh(t)})"
            if o==7: return f"({x} <<% {s.sh(t)})"
            if o==8: return f"({x} / {k})"
            if o==9: return f"({x} % {k})"
            if o==10: return f"(!{x})"
            if o==11: w=s.c(*[q for q in BITS if q!=t]); return f"(({x} as% {w}) as% {t})"
            if o==12: return f"(if {s.cond()} {{ {x} }} else {{ {y} }})"
            if o==13: return f"({x} & {s.mask()})"
            return f"({x} {s.c('+','-','*','/','%')} {y})" if s.c(0,1) else x
        return go(depth)
    def mask(s):
        """A run of low ones, or of high ones: for a signed type the latter is negative."""
        N=BITS[s.t]; n=s.r.randrange(1,N if s.t[0]=="u" else N-1)
        if s.r.random()<.7: return str(2**n-1)
        n=s.c(0,0,n); return s.lit(-2**n) if s.t[0]=="i" else str(2**N-2**n)
    def cond(s): return f"{s.v()} {s.c('<','<=','==','!=','>','>=')} {s.c(s.v(),str(s.k(s.t)))}"
    def guard(s): return s.cond()
    def claim(s):
        r=s.r; t=s.t; N=BITS[t]; lo,hi=lim(t); x,y,z=s.v(),s.v(),s.v(); d=s.d(); D=(f" + {d}" if d>0 else f" - {-d}" if d<0 else ""); k=s.k(t); j=s.sh(t); M=2**r.randrange(1,N-1)-1; q=s.r.randrange(26); rel=s.c("==","==","<=",">=")
        if q>23: m=s.mask(); return f"{x} {s.c('&','&','&','|','^')} {m} {s.c('==','<=','>=','>=','<')} {s.c(str(x),'0','0',m)}{D if r.random()<.3 else ''}"
        if q==0: return f"{x} & {M} {s.c('<=','==','<')} {s.c(M+d,str(x)+' % '+str(M+1)+D)}"
        if q==1: return f"{x} >> {j} {rel} {x} / {2**j}{D}"
        if q==2: w=s.c(*BITS); return f"{x} as% {w} {rel} {x} % {2**BITS[w]}{D}"
        if q==3: return f"({x} & {M}) + ({x} & (!{M})) {rel} {x}{D}"
        if q==4: return f"{x} | {y} {rel} {s.c(x,y,f'{x} + {y}')}{D}"
        if q==5: return f"({x} ^ {y}) ^ {y} == {x}{D}"
        if q==6: return f"{x} <<% {j} {rel} {x} * {2**j} % {2**(N+s.c(0,0,1,-1))}{D}"
        if q==7: o=s.c('+','-','*'); return f"{x} {o}% {y} {rel} ({x} {o} {y}) % {2**(N+s.c(0,0,0,-1))}{D}"
        if q==8: return f"{y} != 0 ==> {x} / {y} * {y} + {x} % {y} {rel} {x}{D}"
        if q==9: return f"{y} > 0 ==> {x} % {y} {s.c('<','<=')} {y}{D}"
        if q==10: return f"{x} / {k} {rel} {s.c(x,f'{x} / {max(1,k-1)}')}{D}"
        if q==11: k2=s.c(2,3,4,8,10,16); return f"{x} / {k} / {k2} {rel} {x} / {k*k2}{D}"
        if q==12: return f"({x} + {y}) / {k} {rel} {x} / {k} + {y} / {k}{D}"
        if q==13: k2=s.c(2,3,4,8,10,16); return f"{x} % {k*s.c(1,k2)} % {k2} {rel} {x} % {k2}{D}"
        if q==14: return f"{x} {s.c('<','<=','>=','>')} {s.c(hi,lo,k,M)}{D}"
        if q==15: return f"{x} {s.c('+','-','*')} {y} {rel} {s.c(z,2*hi,lo-hi,hi*hi)}{D}"
        if q==16: return f"{s.cond()} ==> {s.cond()}"
        if q==17: return f"({s.cond()} && {s.cond()}) ==> {x} {rel} {y}{D}"
        if q==18: return f"{x} & {y} {rel} {s.c(x,y)}{D}"
        if q==19: return f"{x} % {k} {rel} {x} - {x} / {k} * {k}{D}"
        if q==20: return f"{x} * {k} / {k} {rel} {x}{D}"
        if q==21: return f"!{x} {rel} {hi if lo==0 else -1} - {x}{D}"
        if q==22: return f"{s.cond()} || {s.cond()}"
        return f"({x} >> {j}) * {2**j} + ({x} & {2**j-1}) {rel} {x}{D}"
    def let(s):
        s.n+=1; n=f"x{s.n}"; e=s.expr(s.r.randrange(1,3)); s.vars[n]=s.t; return n,f"let {n}: {s.t} = {e};"
    def pair(s):
        """The truncated quotient and remainder of one division, and a law about them."""
        x=s.v(); k=s.c(2,3,7,8,10,16,100); y=str(k); d=s.d(); D=(f" + {d}" if d>0 else f" - {-d}" if d<0 else "")
        out=[]
        if s.r.random()<.5: y=s.v(); out.append(f"if {y} == 0{f' || {y} == -1' if s.t[0]=='i' else ''} {{ return; }}")
        out.append(f"let q: {s.t} = {x} / {y}; let m: {s.t} = {x} % {y};")
        out.append("assert "+s.c(f"m >= 0{D}",f"{x} >= 0 ==> m >= 0{D}",f"{x} <= 0 ==> m <= 0{D}",f"m > -{y}{D}",f"m < {y}{D}",f"q * {y} + m == {x}{D}",f"q * {y} <= {x}{D}",f"m != 0 || q * {y} == {x}",f"{x} >= 0 ==> q == {x} / {y}{D}",f"q == {x} / {y}{D}",f"m == {x} % {y}{D}",f"{x} >= 0 && {y} > 0 ==> q <= {x}{D}",f"{x} < 0 ==> m < 0{D}",f"m == 0 ==> {x} % {y} == 0{D}")+";")
        return out
    def body(s):
        r=s.r; out=[]
        for _ in range(r.randrange(0,4)):
            if r.random()<.35: out.append(f"if !({s.guard()}) {{ return; }}")
            else: out.append(s.let()[1])
        q=r.random()
        if q>.86: return out+s.pair()
        if q<.2:
            # A counting loop with a claimed invariant.
            c0=r.randrange(1,9); st=r.randrange(1,4); lim_=r.randrange(1,40); d=s.d()
            out.append(f"let mut i: u32 = 0; let mut n: u32 = {c0};")
            inv=s.c(f"n == {c0} + i * {st}"+(f" + {d}" if d>0 else ""),f"n >= i",f"n <= {c0} + {st} * i",f"n % {st} == {c0%st}",f"n >= {c0}")
            out.append(f"while i < {lim_} invariant {inv} && i <= {lim_} decreases {lim_} - i {{ i += {s.c(1,1,2)}; n +%= {st}; }}".replace("n +%= ","n = n +% "))
            out.append(f"assert {s.c(f'n == {c0+st*lim_+d}',f'n >= {c0+d}',f'i == {lim_}',f'i <= {lim_+d}',f'n <= {c0+st*lim_+d}')};")
        elif s.arr:
            m=r.randrange(2,6); s.m=m
            out.append(f"let mut z: [{s.t}; {m}] = [{s.v()}; {m}];")
            for _ in range(r.randrange(1,4)): out.append(f"if p < {m} {{ z[{s.c('p',str(r.randrange(m)))}] = {s.expr(1)}; }}")
            i,j=r.randrange(m),r.randrange(m)
            out.append("assert "+s.c(f"z[{i}] == {s.v()}",f"p < {m} ==> z[p] == {s.v()}",f"p == {i} ==> z[p] == z[{j}]",f"forall |i in 0..{m}| z[i] == {s.v()}",f"forall |i in 0..{m}| i != p ==> z[i] == {s.v()}",f"z[{i}] <= {s.k(s.t)} || z[{i}] > z[{j}]",f"exists |i in 0..{m}| z[i] == {s.v()}")+";")
        else: out.append(f"assert {s.claim()};")
        return out
    def text(s):
        b=s.body(); return f"fn {s.name}(a: {s.t}, b: {s.t}, p: usize) {{\n    "+"\n    ".join(b)+"\n}\n"
def driver(r, units, keep):
    """The kept units and a `main` that runs each of them on 11 x 11 boundary values."""
    tabs = {t: table(r, t, 11) for t in sorted({u.t for u, _ in units})}
    use = [(u, x) for u, x in units if keep is None or u.name in keep]
    kinds = sorted({u.t for u, _ in use})
    out = "".join(x for _, x in use)
    for t in kinds:
        vals = ", ".join(f"{t}::MIN" if x < 0 and x == lim(t)[0] else str(x) for x in tabs[t])
        inner = 6 if any(u.arr for u, _ in use) else 1
        calls = "".join(f"        {u.name}(v[i], v[j], p);\n" for u, _ in use if u.t == t)
        out += f"fn all_{t}() {{\n    let v: [{t}; 11] = [{vals}];\n    for i in 0usize..11 {{ for j in 0usize..11 {{ for p in 0usize..{inner} {{\n{calls}    }} }} }}\n}}\n"
    return out + "fn main() {\n" + "".join(f"    all_{t}();\n" for t in kinds) + "}\n"


def program(seed, keep=None, count=16):
    r = random.Random(seed)
    fs = [F(r, f"f{i}") for i in range(count)]
    return driver(r, [(f, f.text()) for f in fs], keep)
