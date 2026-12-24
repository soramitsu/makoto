"""Independent body projections for the deferred SVE operations."""
import re

import effect_vector_reader as base
from effect_vector_reader import E,PREV,VL
from open_operands import check


class Reader(base.Generated):
    # Called only after the single result store has been classified.
    is_bit_store = False

    def expr(self,e):
        if e[0]=="string":
            check(re.fullmatch(r'"?src/instrs64_sve.sail:[\d.-]+"?',e[1]),"unexpected location")
            return "location"
        if e==("var","false"):
            return "false"
        if e[0] in ("==","<=","<","*"):
            return e[0],self.expr(e[1]),self.expr(e[2])
        return super().expr(e)

    def call(self,k,a):
        if k=="COPY:lbits":
            x, = a
            return x
        if k=="sail_assert":
            check(len(a)==2 and a[1]=="location","malformed assertion")
            self.events.append(("assert",a[0]))
            return "UNIT"
        if k in ("zSP_read","zV_read"):
            self.events.append((k[1:],*a))
            return self.events[-1]
        if k in ("zLastActiveElement","zPredicateElement","zBit","zROR",
                 "zUnsignedRSqrtEstimate","zUnsignedRecipEstimate"):
            return (k[1:],*a)
        if k=="zElem_set" and len(a)==3:
            check(self.is_bit_store,"bad element arity")
            return ("bitUpdate",*a)
        if k in ("replicate_bits","CONVERT_OF:fbits:sbits","CONVERT_OF:sbits:fbits"):
            return (k,*a)
        return super().call(k,a)


START = [("zCheckSVEEnabled","UNIT"),("test","have_exception")]


def project(k,text,params):
    # Use the existing parser's declaration syntax for local real variables.
    # Preserve the constructors, destructors and all operations on them.
    text = re.sub(r"\breal (zgaz3\d+);",r"sail_int \1;",text)
    if re.search(r"\bzs\b",text):
        check(not re.search(r"\bze\b",text),"ambiguous index")
        text = re.sub(r"\bzs\b","ze",text)
    bit_store = "update_lbits(" in text
    if bit_store:
        check("zElem_set(" not in text,"mixed write forms")
        text = text.replace("update_lbits(","zElem_set(")
    typ,args,ins = base.parse(k,text)
    check(typ=="unit" and args==tuple((c,n) for _,n,_,c in params),"C signature")
    trap = Reader(ins,args,True,{})
    check(trap.walk(0,len(ins))==START,"exception transfer")
    cost = [len(ins),0]
    def path(decisions):
        m = Reader(ins,args,False,decisions)
        m.is_bit_store = bit_store
        trace = m.walk(0,len(ins))
        check(trace and trace[:2]==START,"access start")
        cost[1] += 1
        return trace[2:]
    return base.explore(path),cost


# Each plan is keyed by both the Sail pattern and complete normalised body.
TEMPLATES = {
    "chooseLast": ("(VL, dn, esize, g, isBefore, m)", """
        CheckSVEEnabled(); let 'VL = VL; let 'PL = DIV(VL, 8); let 'elements = DIV(VL, esize); let
        mask : bits('PL) = P_read(g, PL); let operand1 : bits('VL) = Z_read(dn, VL); let operand2
        : bits('VL) = Z_read(m, VL); result : bits('VL) = undefined; last : int =
        LastActiveElement(mask, esize); if last < 0 then { result = operand1 } else { if
        not_bool(isBefore) then { last = last + 1; if last >= elements then { last = 0 }; () };
        let 'last = last; foreach (e from 0 to (elements - 1) by 1 in inc) { result =
        Elem_set(result, e, esize, Elem_read(operand2, last, esize)) } }; Z_set(dn, VL) = result"""),
    "copyX": ("(VL, d, esize, g, n)", """
        CheckSVEEnabled(); let 'VL = VL; let 'PL = DIV(VL, 8); let 'elements = DIV(VL, esize); let
        mask : bits('PL) = P_read(g, PL); result : bits('VL) = Z_read(d, VL); if
        AnyActiveElement(mask, esize) then { operand1 : bits(64) = undefined; if n == 31 then {
        operand1 = SP_read() } else { operand1 = X_read(n, 64) }; foreach (e from 0 to (elements -
        1) by 1 in inc) { if ActivePredicateElement(mask, e, esize) then { result =
        Elem_set(result, e, esize, operand1[esize - 1 .. 0]) }; () } }; Z_set(d, VL) = result"""),
    "copyV": ("(VL, d, esize, g, n)", """
        CheckSVEEnabled(); let 'VL = VL; let 'PL = DIV(VL, 8); let 'elements = DIV(VL, esize); let
        mask : bits('PL) = P_read(g, PL); let operand1 : bits('esize) = if AnyActiveElement(mask,
        esize) then V_read(n, esize) else Zeros(esize); result : bits('VL) = Z_read(d, VL);
        foreach (e from 0 to (elements - 1) by 1 in inc) { if ActivePredicateElement(mask, e,
        esize) then { result = Elem_set(result, e, esize, operand1) }; () }; Z_set(d, VL) = result"""),
    "duplicateQ": ("(VL, d, esize, index, n)", """
        CheckSVEEnabled(); let 'VL = VL; let 'PL = DIV(VL, 8); let 'segments = DIV(VL, 128); let
        'elements = DIV(128, esize); let operand : bits('VL) = Z_read(n, VL); result : bits('VL) =
        undefined; element : bits('esize) = undefined; foreach (s from 0 to (segments - 1) by 1 in
        inc) { element = Elem_read(operand, s * elements + index, esize); result =
        Elem_set(result, s, 128, Replicate(element, DIV(128, esize))) }; Z_set(d, VL) = result"""),
    "duplicateX": ("(VL, d, esize, n)", """
        CheckSVEEnabled(); let 'VL = VL; let 'elements = DIV(VL, esize); let 'PL = DIV(VL, 8);
        operand : bits(64) = undefined; if n == 31 then { operand = SP_read() } else { operand =
        X_read(n, 64) }; result : bits('VL) = undefined; foreach (e from 0 to (elements - 1) by 1
        in inc) { result = Elem_set(result, e, esize, operand[esize - 1 .. 0]) }; Z_set(d, VL) =
        result"""),
    "moveP": ("(VL, d, esize, imm, n)", """
        CheckSVEEnabled(); let 'VL = VL; let 'PL = DIV(VL, 8); let 'elements = DIV(VL, esize); let
        operand : bits('PL) = P_read(n, PL); result : bits('VL) = undefined; if imm == 0 then {
        result = Zeros(VL) } else { result = Z_read(d, VL) }; foreach (e from 0 to (elements - 1)
        by 1 in inc) { result[elements * imm + e] = Bit(PredicateElement(operand, e, esize)) };
        Z_set(d, VL) = result"""),
    "divideR": ("(VL, dn, esize, g, m, is_unsigned)", """
        CheckSVEEnabled(); let 'VL = VL; let 'PL = DIV(VL, 8); let 'elements = DIV(VL, esize); let
        mask : bits('PL) = P_read(g, PL); let operand1 : bits('VL) = Z_read(dn, VL); let operand2
        : bits('VL) = if AnyActiveElement(mask, esize) then Z_read(m, VL) else Zeros(VL); result :
        bits('VL) = undefined; foreach (e from 0 to (elements - 1) by 1 in inc) { let 'element1 =
        asl_Int(Elem_read(operand1, e, esize), is_unsigned); if ActivePredicateElement(mask, e,
        esize) then { let 'element2 = asl_Int(Elem_read(operand2, e, esize), is_unsigned);
        quotient : int = undefined; if element1 == 0 then { quotient = 0 } else { quotient =
        RoundTowardsZero(Real(element2) / Real(element1)) }; let 'quotient = quotient; result =
        Elem_set(result, e, esize, quotient[esize - 1 .. 0]) } else { result = Elem_set(result, e,
        esize, Elem_read(operand1, e, esize)) } }; Z_set(dn, VL) = result"""),
    "divide": ("(VL, dn, esize, g, m, is_unsigned)", """
        CheckSVEEnabled(); let 'VL = VL; let 'PL = DIV(VL, 8); let 'elements = DIV(VL, esize); let
        mask : bits('PL) = P_read(g, PL); let operand1 : bits('VL) = Z_read(dn, VL); let operand2
        : bits('VL) = if AnyActiveElement(mask, esize) then Z_read(m, VL) else Zeros(VL); result :
        bits('VL) = undefined; foreach (e from 0 to (elements - 1) by 1 in inc) { let 'element1 =
        asl_Int(Elem_read(operand1, e, esize), is_unsigned); if ActivePredicateElement(mask, e,
        esize) then { let 'element2 = asl_Int(Elem_read(operand2, e, esize), is_unsigned);
        quotient : int = undefined; if element2 == 0 then { quotient = 0 } else { quotient =
        RoundTowardsZero(Real(element1) / Real(element2)) }; let 'quotient = quotient; result =
        Elem_set(result, e, esize, quotient[esize - 1 .. 0]) } else { result = Elem_set(result, e,
        esize, Elem_read(operand1, e, esize)) } }; Z_set(dn, VL) = result"""),
    "extend": ("(VL, d, esize, g, n, s_esize, is_unsigned)", """
        CheckSVEEnabled(); let 'VL = VL; let 'PL = DIV(VL, 8); let 'elements = DIV(VL, esize); let
        mask : bits('PL) = P_read(g, PL); let operand : bits('VL) = if AnyActiveElement(mask,
        esize) then Z_read(n, VL) else Zeros(VL); result : bits('VL) = Z_read(d, VL); foreach (e
        from 0 to (elements - 1) by 1 in inc) { if ActivePredicateElement(mask, e, esize) then {
        let element : bits('esize) = Elem_read(operand, e, esize); assert(constraint((0 <=
        's_esize - 1 & 's_esize - 1 < 'esize))); result = Elem_set(result, e, esize,
        Extend(element[s_esize - 1 .. 0], esize, is_unsigned)) }; () }; Z_set(d, VL) = result"""),
    "recip": ("(VL, d, esize, g, n)", """
        CheckSVEEnabled(); let 'VL = VL; let 'PL = DIV(VL, 8); let 'elements = DIV(VL, esize); let
        mask : bits('PL) = P_read(g, PL); let operand : bits('VL) = if AnyActiveElement(mask,
        esize) then Z_read(n, VL) else Zeros(VL); result : bits('VL) = Z_read(d, VL); foreach (e
        from 0 to (elements - 1) by 1 in inc) { if ActivePredicateElement(mask, e, esize) then {
        let element : bits('esize) = Elem_read(operand, e, esize); result = Elem_set(result, e,
        esize, UnsignedRecipEstimate(element)) }; () }; Z_set(d, VL) = result"""),
    "rsqrt": ("(VL, d, esize, g, n)", """
        CheckSVEEnabled(); let 'VL = VL; let 'PL = DIV(VL, 8); let 'elements = DIV(VL, esize); let
        mask : bits('PL) = P_read(g, PL); let operand : bits('VL) = if AnyActiveElement(mask,
        esize) then Z_read(n, VL) else Zeros(VL); result : bits('VL) = Z_read(d, VL); foreach (e
        from 0 to (elements - 1) by 1 in inc) { if ActivePredicateElement(mask, e, esize) then {
        let element : bits('esize) = Elem_read(operand, e, esize); result = Elem_set(result, e,
        esize, UnsignedRSqrtEstimate(element)) }; () }; Z_set(d, VL) = result"""),
    "rotate": ("(VL, dn, esize, m, rot)", """
        CheckSVEEnabled(); let 'VL = VL; let 'elements = DIV(VL, esize); let operand1 : bits('VL)
        = Z_read(dn, VL); let operand2 : bits('VL) = Z_read(m, VL); result : bits('VL) =
        undefined; foreach (e from 0 to (elements - 1) by 1 in inc) { let element1 : bits('esize)
        = Elem_read(operand1, e, esize); let element2 : bits('esize) = Elem_read(operand2, e,
        esize); assert(constraint('rot >= 0)); result = Elem_set(result, e, esize,
        ROR(EOR(element1, element2), rot)) }; Z_set(dn, VL) = result"""),
}


def source(pattern,body):
    fields = " ".join(pattern.split())," ".join(body.split())
    modes = [k for k,(p,s) in TEMPLATES.items() if fields==(p," ".join(s.split()))]
    check(len(modes)==1,"unexpected Sail body")
    return modes[0]


D,W,G,N,S,U = (("arg",i) for i in range(1,7))
PL = ("DIV",VL,8)
MASK = ("P_read",G,PL)
COUNT = ("DIV",VL,W)
ANY = ("AnyActiveElement",MASK,W)
ACTIVE = ("ActivePredicateElement",MASK,E,W)
UNDEF = ("undefined",VL)


def expected(mode,decisions):
    log = []
    def read(*args):
        log.append(args)
        return args
    def test(q):
        return base.choose(log,decisions,q)
    def z(x):
        return read("Z_read",x,VL)
    def elem(t,i=E):
        return ("Elem_read",t,i,W)
    def scalar(x):
        if test(("==",x,31)):
            value = read("SP_read","UNIT")
        else:
            value = ("CONVERT_OF:fbits:sbits",read("X_read",x,64),"true")
        return ("slice",("width",64,value),("-",W,1),0)
    def write(x):
        return ("Elem_set",PREV,E,W,x)
    def action():
        if mode=="rotate":
            a,b = z(D),z(G)
            read("assert",(">=",N,0))
            return UNDEF,COUNT,write(("ROR",("EOR",elem(a),elem(b)),N))
        if mode=="duplicateX":
            return UNDEF,COUNT,write(scalar(G))
        if mode=="duplicateQ":
            size = ("DIV",128,W)
            idx = ("+",("*",E,size),G)
            val = ("replicate_bits",elem(z(N),idx),size)
            return UNDEF,("DIV",VL,128),("Elem_set",PREV,E,128,val)
        if mode in ("moveP","moveZero"):
            mask = read("P_read",N,PL)
            init = ("Zeros",VL) if mode=="moveZero" or test(("==",G,0)) else z(D)
            bit = ("Bit",("PredicateElement",mask,E,W))
            return init,COUNT,("bitUpdate",PREV,("+",("*",COUNT,G),E),bit)
        read(*MASK)
        if mode=="chooseLast":
            old,b = z(D),z(S)
            last = ("LastActiveElement",MASK,W)
            if test(("<",last,0)):
                return old
            if test(("not_bool",N)):
                last = ("+",last,1)
                if test((">=",last,COUNT)):
                    last = 0
            return UNDEF,COUNT,write(elem(b,last))
        if mode=="copyX":
            old = z(D)
            if not test(ANY):
                return old
            val = scalar(N)
            return old,COUNT,write(val) if test(ACTIVE) else PREV
        if mode in ("divide","divideR"):
            old = z(D)
            right = z(N) if test(ANY) else ("Zeros",VL)
            bit = elem(old)
            if test(ACTIVE):
                x,y = (("asl_Int",elem(b),S) for b in (old,right))
                if mode=="divideR":
                    x,y = y,x
                val = 0 if test(("==",y,0)) else ("RoundTowardsZero",("/",("Real",x),("Real",y)))
                bit = ("slice",val,("-",W,1),0)
            return UNDEF,COUNT,write(bit)
        if mode=="copyV":
            val = read("V_read",N,W) if test(ANY) else ("Zeros",W)
        else:
            val = elem(z(N) if test(ANY) else ("Zeros",VL))
        old = z(D)
        if not test(ACTIVE):
            return old,COUNT,PREV
        if mode=="extend":
            hi = ("-",S,1)
            read("assert",("<",hi,W) if test(("<=",0,hi)) else "false")
            val = ("Extend",("slice",val,hi,0),W,U)
        elif mode in ("rsqrt","recip"):
            name = "UnsignedRSqrtEstimate" if mode=="rsqrt" else "UnsignedRecipEstimate"
            val = ("width",32,("CONVERT_OF:fbits:sbits",(name,val),"true"))
        else:
            check(mode=="copyV","mode")
        return old,COUNT,write(val)
    plan = action()
    out = plan if plan[0]=="Z_read" else ("fold",*plan)
    read("zZ_set",D,VL,out)
    return log


def generated(k,text,sig):
    trace,cost = project(k,text,sig["parameters"])
    options = []
    for mode in TEMPLATES:
        # The byte form uses a constant immediate zero, so the C has no test.
        choice = "moveZero" if mode=="moveP" and sig["finite"].get("imm")==[0] else mode
        if base.explore(lambda branch: expected(choice,branch))==trace:
            options.append(mode)
    check(len(options)==1,"unexpected C transfer "+k)
    return options[0],cost
