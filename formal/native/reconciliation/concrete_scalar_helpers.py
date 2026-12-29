"""Symbolically read register wires, saturation branches and AddWithCarry."""
import re

from execution_dimensions import check
import execution_helpers_paths as lang
import effect_a32_helpers as arithmetic
from operand_proofs import digest

TAGS = ("X_read","X_set","SignedSatQ","SignedSat","UnsignedSatQ","UnsignedSat","ZeroUnsignedSatQ")
INPUT = object()


def cut(x,hi,lo):
    check(0<=lo<=hi<64,"slice range")
    if x is INPUT:
        return tuple(i+2 for i in range(lo,hi+1))
    if type(x)==int:
        return tuple((x>>i)&1 for i in range(lo,hi+1))
    check(type(x)==tuple and hi<len(x),"bad slice input")
    return x[lo:hi+1]


class Machine(lang.Machine):
    def begin(self,branch=None):
        self.tests,self.events,self.branch = [],[],branch

    def compare(self,op,x,y):
        if x is INPUT:
            check(type(y)==int and self.branch in ("above","below","inside"),"symbolic compare")
            self.tests.append((op,y))
            return self.branch==("above" if op==">" else "below")
        return x>y if op==">" else x<y

    def eval(self,node,env):
        op,*a = node
        if op in (">","<"):
            return self.compare(op,*(self.eval(x,env) for x in a))
        if op=="<=":
            return self.eval(a[0],env)<=self.eval(a[1],env)
        if op=="slice":
            return cut(*(self.eval(x,env) for x in a))
        if node==("call","Zeros",()):
            return (0,)*env["M"]
        return super().eval(node,env)

    def primitive(self,k,args):
        if k in ("gt","lt"):
            return self.compare(">" if k=="gt" else "<",*args)
        if k in ("gteq","lteq"):
            x,y = args
            return x>=y if k=="gteq" else x<=y
        if k=="zneq_int": return args[0]!=args[1]
        if k=="pow2": return 1<<args[0]
        if k in ("neg_int","negate"): return -args[0]
        if k=="z__id": return args[0]
        if k in ("zinteger_subrange","vector_subrange_lbits"): return cut(*args)
        if k in ("vector_update_subrange_lbits","replaceField"):
            x,hi,lo,y = args
            check(0<=lo<=hi<len(x) and len(y)==hi-lo+1,"range update")
            return x[:lo]+y+x[hi+1:]
        if k in ("zget_R","_R"):
            i, = args
            self.events.append(("read",i))
            return cut(INPUT,63,0)
        if k in ("zset_R","emit"):
            i,x = args
            self.events.append(("write",i,x))
            return ()
        if k=="CONVERT_OF:lbits:sbits":
            check(args[1] is True,"sbits direction")
            return args[0]
        return super().primitive(k,args)


def parse(k,s,c):
    if not c:
        check("replaceField" not in s and "emit(" not in s,"reserved tokens")
        s = s.replace("2 ^ (N - 1)","pow2(N - 1)")
        s = s.replace("_R(n) = ZeroExtend(value_name, 64)","emit(n, ZeroExtend(value_name, 64))")
        s = s.replace("fullresult[N - 1 .. 0] = result[N - 1 .. 0]",
                      "fullresult = replaceField(fullresult, N - 1, 0, result[N - 1 .. 0])")
    return lang.parse(s,k,c)


def sat(machine,k,n,w):
    signed = k.startswith("Signed")
    zero = k=="ZeroUnsignedSatQ"
    low,high = (-(1<<(n-1)),(1<<(n-1))-1) if signed else (0,(1<<n)-1)
    for branch in ("above","below","inside"):
        machine.begin(branch)
        args = [INPUT,n,w] if zero else [INPUT,n]
        result = machine.invoke(k,*args)
        tests = [(">",high)]+([] if branch=="above" else [("<",low)])
        check(machine.tests==tests and not machine.events,"saturation comparison "+k)
        x = {"above":high,"below":low,"inside":INPUT}[branch]
        value = (cut(x,n-1,0) if n else ())+(0,)*(w-n)
        expect = (value,branch!="inside") if k.endswith("Q") else value
        check(result==expect,"wrong saturation path "+str((k,n,w,branch,result,expect)))
    return k,n,w,low,high


def route(machine,k,i,w):
    machine.begin()
    if k=="X_read":
        value = machine.invoke(k,i,w)
        events = [] if i==31 else [("read",i)]
        check(value==((0,)*w if i==31 else cut(INPUT,w-1,0)),"wrong X read")
    else:
        value = cut(INPUT,w-1,0)
        expect = () if machine.c else 0
        check(machine.invoke(k,i,w,value)==expect,"wrong X result")
        events = [] if i==31 else [("write",i,value+(0,)*(64-w))]
    check(machine.events==events and not machine.tests,"X routing")
    return k,i,w,events


def extract(text,c):
    machine = Machine(c,{k:parse(k,text[k],c) for k in TAGS})
    rows = [sat(machine,k,n,n) for k in TAGS[2:-1] for n in range(1,33)]
    rows += [sat(machine,TAGS[-1],n,w) for w in (16,32) for n in range(w)]
    routes = [route(machine,k,i,w) for k in TAGS[:2] for i in range(32)
              for w in ((8,16,32,64) if k=="X_read" else (32,64))]
    return dict(saturate=rows,routes=routes)


def checked(files,model,spans):
    base = files["src/v8_base.sail"]
    src,gen = {},{}
    for k in TAGS:
        src[k], = re.findall("^function "+k+r" [^=\n]+ = \{.*?^}",base,re.M|re.S)
        gen[k] = model[spans["z"+k]].decode()
    rows = extract(src,False)
    check(rows==extract(gen,True),"different helpers")
    a,b = arithmetic.sources(files,model,spans)
    add,_ = arithmetic.arithmetic(a,b)
    rows["add32"] = add
    rows["pins"] = [{k:digest(v.encode()) for k,v in d.items()} for d in (src,gen,a,b)]
    return rows
