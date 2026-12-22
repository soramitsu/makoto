"""Range checks for machine-integer conversions and source lane accesses."""
from collections import Counter
from functools import lru_cache

from effect_vector_reader import E
from effect_vector_terms import width
from open_operands import check


def machine(params,domain,conversions,plan):
    """For every element size, propagate intervals through each narrowed
    term. Track signed interpretation separately from extraction."""
    lo,hi = 0,0
    for w in domain["esize"]:
        @lru_cache(None)
        def interval(t):
            if isinstance(t,int):
                return t,t
            k,*rest = t
            if t==E:
                return 0,2048//(w*(1+plan[2]))-1
            x = rest[0]
            if k=="arg":
                name = params[x][0]
                ds = [w] if name=="esize" else domain[name]
                return min(ds),max(ds)
            if k in ("SInt","UInt"):
                a,b = interval(width(x))
                check(0<a==b<=128,"unknown integer extraction width")
                if k=="SInt":
                    return -(1<<(b-1)),(1<<(b-1))-1
                return 0,(1<<b)-1
            a,b = interval(x)
            if k=="Abs":
                return 0,max(abs(a),abs(b))
            c,d = interval(rest[1])
            if k=="*":
                vs = [a*c,b*c,a*d,b*d]
                return min(vs),max(vs)
            if k=="+":
                return a+c,b+d
            if k=="-":
                return a-d,b-c
            if k in ("Min","Max"):
                f = min if k=="Min" else max
                return f(a,c),f(b,d)
            check(k in ("DIV","MOD") and a>=0 and 0<c==d,"unknown machine expression "+str(t))
            return (a//c,b//c) if k=="DIV" else (0,c-1)
        for term in set(conversions):
            a,b = interval(term)
            check(-(1<<63)<=a<=b<1<<63,"unsafe int64 expression "+str(term))
            lo,hi = min(lo,a),max(hi,b)
    return [len(conversions),len(set(conversions)),lo,hi]


def terms(t):
    if isinstance(t,tuple):
        if t and isinstance(t[0],str):
            yield t
        for x in t:
            yield from terms(x)


def leaves(t,even=None):
    if t[0]=="done":
        yield t[1],even
        return
    if t[1]==("IsEven",E):
        yield from leaves(t[2],True)
        yield from leaves(t[3],False)
    else:
        yield from leaves(t[2],even)
        yield from leaves(t[3],even)


def bounds(params,domain,tree,plan):
    """Enumerate index expressions over finite parameter domains. Check
    the index extrema for all iterations, respecting pairwise parity."""
    check(domain["VL"]==[128,256,512,1024,2048],"length domain")
    reg = {p[0]:domain[p[0]] for p in params if p[0] in ("a","d","da","dn","g","m","n","v")}
    check(all(0<=min(ds)<=max(ds)<(16 if name in ("g","v") else 32) for name,ds in reg.items()),
          "register index")
    cases = set()
    for leaf,even in leaves(tree):
        for node in terms(leaf):
            if node[0] in ("Elem_read","Elem_set"):
                cases.add((node[2],node[3],even))
    checked = 0
    for w in domain["esize"]:
        step = w*(1+plan[2])
        check(w in (8,16,32,64,128) and 128%step==0,"width")
        for vl in domain["VL"]:
            n = vl//step
            check(n*step==vl and 0<n<=256,"loop coverage")
            @lru_cache(None)
            def extrema(t,i):
                if isinstance(t,int):
                    return t,t
                if t==E:
                    return i,i
                op,a,*rest = t
                if op=="arg":
                    name = params[a][0]
                    choices = [w] if name=="esize" else domain[name]
                    return min(choices),max(choices)
                x,y = extrema(a,i)
                l,h = extrema(rest[0],i)
                if op=="+":
                    return x+l,y+h
                if op=="-":
                    return x-h,y-l
                if op=="*":
                    return x*l,y*h
                check(op in ("DIV","MOD") and x==y and h==l and h>0,"index expression "+str(t))
                r = x//h if op=="DIV" else x%h
                return r,r
            for idx,size,even in cases:
                a,b = extrema(size,0)
                check(0<a==b<=128,"read/write size")
                for i in range(n):
                    if even is not None and (i%2==0)!=even:
                        continue
                    x,y = extrema(idx,i)
                    check(0<=x<=y and (y+1)*a<=vl,"read/write outside current VL")
                    checked += 1
    return checked
