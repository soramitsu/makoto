"""Independent Sail template and symbolic C readers for predicate writers."""
import re

import effect_vector_reader as vector
from inner_effects_reader import parse
from open_operands import check

LOGIC = {"pAnd":"element1 & element2","pBic":"element1 & not_vec(element2)",
         "pEor":"EOR(element1, element2)","pNand":"not_vec(element1 & element2)",
         "pNor":"not_vec(element1 | element2)","pOrn":"element1 | not_vec(element2)",
         "pOrr":"element1 | element2","pSel":"element1"}
CMP = ("immediate","vector","wide")
ORDER = ("EQ","NE","GE","LT","GT","LE")
TAGS = ("EQ","NE","GE","GT","LT","LE","UN")
SYMBOL = dict(zip(ORDER,["==","!=",">=","<",">","<="],strict=True))
CALL = dict(zip(ORDER,["eq_int","zneq_int","gteq","lt","gt","lteq"],strict=True))
HEAD = "CheckSVEEnabled(); let 'VL = VL; let 'PL = DIV(VL, 8); "
START = HEAD+"let 'elements = DIV(VL, esize); let mask : bits('PL) = P_read(g, PL); "
SHAPE = "result : bits('PL) = undefined; let 'psize = DIV(esize, 8); "+vector.LOOP
BITS = "if ActivePredicateElement(mask, e, esize) then { "
FLAGS = "(PSTATE.N @ PSTATE.Z @ PSTATE.C @ PSTATE.V) = PredTest(mask, result, esize)"
END = "P_set(d, PL) = result"
SIMPLE = {"pFalse":HEAD+"P_set(d, PL) = Zeros(PL)",
          "pRev":HEAD+"let operand : bits('PL) = P_read(n, PL); "
                     "let result : bits('PL) = Reverse(operand, DIV(esize, 8)); "+END}


def template(kind):
    def write(expr):
        return "result = Elem_set(result, e, psize, ZeroExtend("+expr+", psize)) }"
    if kind in SIMPLE:
        return SIMPLE[kind]
    text = START
    if kind in LOGIC:
        for i,arg in enumerate("nm",1):
            text += f"let operand{i} : bits('PL) = P_read({arg}, PL); "
        text += SHAPE
        for i in (1,2):
            text += f"let element{i} : bits(1) = PredicateElement(operand{i}, e, esize); "
        text += BITS+write(LOGIC[kind])+" else { "+write("element2" if kind=="pSel" else "0b0")+" }; "
        if kind!="pSel":
            text += "if setflags then { "+FLAGS+" }; "
    else:
        for i,arg in enumerate("n" if kind=="immediate" else "nm",1):
            text += (f"let operand{i} : bits('VL) = if AnyActiveElement(mask, esize) then "
                     f"Z_read({arg}, VL) else Zeros(VL); ")
        text += SHAPE+"let 'element1 = asl_Int(Elem_read(operand1, e, esize), is_unsigned); "
        text += BITS+"cond : bool = undefined; "
        rhs = "imm"
        if kind!="immediate":
            index = "e, esize" if kind=="vector" else "DIV(e * esize, 64), 64"
            text += f"let 'element2 = asl_Int(Elem_read(operand2, {index}), is_unsigned); "
            rhs = "element2"
        text += "match op { "
        for k in ORDER:
            text += "Cmp_"+k+" => { cond = element1 "+SYMBOL[k]+" "+rhs+" }, "
        text += "_ => () }; let pbit : bits(1) = if cond then 0b1 else 0b0; "
        text += write("pbit")+" else { "+write("0b0")+" }; "+FLAGS+"; "
    return text+END


def layout(kind):
    if kind=="pFalse":
        return "VL d".split()
    if kind=="pRev":
        return "VL d esize n".split()
    if kind in LOGIC:
        return "VL d esize g m n".split()+(["setflags"] if kind!="pSel" else [])
    return "VL d esize g".split()+["imm" if kind=="immediate" else "m","n","op","is_unsigned"]


MODES = list(SIMPLE)+list(LOGIC)+list(CMP)
TEMPLATES = {template(k):k for k in MODES}


def source(body,pattern,params):
    k = TEMPLATES[" ".join(body.split())]
    check([p[0] for p in params]==layout(k) and pattern=="("+", ".join(layout(k))+")",
          "Sail predicate formals")
    return k


class Reader(vector.Generated):
    def expr(self,t):
        if t==("var","false"):
            return "false"
        if t[0]=="!=":
            left,right = t[1:]
            check(left[0]=="var" and left[1].startswith("zCmp_"),"enum discriminator")
            return "neq",left[1][5:],self.expr(right)
        if t[0]=="|":
            return "|",self.expr(t[1]),self.expr(t[2])
        return super().expr(t)

    def call(self,k,a):
        if k=="CONVERT_OF:lbits:fbits" and a[1:]==(1,"true"):
            return ("width",1,a[0])
        if k=="zP_set":
            self.events.append((k,*a))
            return "UNIT"
        if k in ("zPredicateElement","zPredTest","safe_rshift","wireNot","wireXor"):
            return k,*a
        if k in CALL.values():
            return k,*a
        return super().call(k,a)


E,VL,PL = vector.E,vector.VL,("DIV",vector.VL,8)
D,W,G,M,N,T,U = (("arg",i) for i in range(1,8))
PSIZE = ("DIV",W,8)
MASK = ("P_read",G,PL)
ACTIVE = ("ActivePredicateElement",MASK,E,W)
ANY = ("AnyActiveElement",MASK,W)
START_EVENTS = [("zCheckSVEEnabled","UNIT"),("test","have_exception")]


def logical(kind):
    x,y = [("zPredicateElement",("P_read",t,PL),E,W) for t in (N,M)]
    def inv(z):
        return "&",("wireNot",z),1
    value = {"pAnd":("&",x,y),"pBic":("&",x,inv(y)),"pEor":("wireXor",x,y),
             "pNand":inv(("&",x,y)),"pNor":inv(("|",x,y)),"pOrn":("|",x,inv(y)),
             "pOrr":("|",x,y),"pSel":x}[kind]
    return value,y if kind=="pSel" else 0


def cases(kind):
    if kind in SIMPLE:
        events = START_EVENTS.copy()
        result = ("Zeros",PL)
        if kind=="pRev":
            events.append(("P_read",G,PL))
            result = ("Reverse",events[-1],PSIZE)
        yield {},events+[("zP_set",D,PL,result)]
        return
    if kind in LOGIC:
        for active in (False,True):
            for flags in ([False] if kind=="pSel" else [False,True]):
                events = START_EVENTS+[MASK,("P_read",N,PL),("P_read",M,PL),("test",ACTIVE)]
                bit = logical(kind)[not active]
                yield {ACTIVE:active,T:flags},finish(events,bit,kind!="pSel",flags)
        return
    for enabled in (False,True):
        events = START_EVENTS+[MASK]
        def load(register):
            events.append(("test",ANY))
            value = ("Z_read",register,VL) if enabled else ("Zeros",VL)
            if enabled:
                events.append(value)
            return value
        left = ("asl_Int",("Elem_read",load(N),E,W),U)
        right = M
        if kind!="immediate":
            idx,w = (E,W) if kind=="vector" else (("DIV",("*",E,W),64),64)
            right = ("asl_Int",("Elem_read",load(M),idx,w),U)
        events.append(("test",ACTIVE))
        yield {ANY:enabled,ACTIVE:False},finish(events,0,False,True)
        for name in TAGS:
            tests = events.copy()
            decisions = {ANY:enabled,ACTIVE:True}
            for k in ORDER:
                q = "neq",k,T
                tests.append(("test",q))
                decisions[q] = k!=name
                if k==name:
                    break
            cond = (CALL[name],left,right) if name!="UN" else "false"
            tests.append(("test",cond))
            for yes in ([False] if name=="UN" else [False,True]):
                yield decisions|{cond:yes},finish(tests,int(yes),False,True)


def finish(events,bit,variable,flags):
    out = events.copy()
    lane = ("ZeroExtend",("width",1,bit),PSIZE)
    step = ("Elem_set",vector.PREV,E,PSIZE,lane)
    result = ("fold",("undefined",PL),("DIV",VL,W),step)
    if variable:
        out.append(("test",T))
    if flags:
        bits = ("zPredTest",MASK,result,W)
        for j,name in enumerate("NZCV"):
            out.append(("zPSTATE.z"+name,("&",("safe_rshift","UINT64_MAX",("-",64,1)),
                                      (">>",bits,3-j))))
    return out+[("zP_set",D,PL,result)]


def generated(k,raw,params):
    check("wireXor" not in raw,"ambiguous xor name")
    r = raw.replace("(zelement1 ^ zelement2)","wireXor(zelement1, zelement2)")
    typ,args,ins = parse(k,r)
    check(typ=="unit" and list(args)==[(c,n) for _,n,_,c in params],"C predicate formals")
    failure = Reader(ins,args,True,{})
    check(failure.walk(0,len(ins))==START_EVENTS,"exception route")
    options = []
    for kind in MODES:
        if layout(kind)!=[p[0] for p in params]:
            continue
        for n,(decisions,expected) in enumerate(cases(kind),1):
            try:
                machine = Reader(ins,args,False,decisions)
                events = machine.walk(0,len(ins))
            except vector.Need:
                break
            if events!=expected:
                break
        else:
            options.append((kind,len(ins),n))
    check(len(options)==1,"unrecognized C transfer "+k)
    return options[0]
