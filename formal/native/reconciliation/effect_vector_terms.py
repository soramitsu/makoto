"""Lower a checked single-accumulator transfer to typed Lean operations."""
from effect_vector_reader import PREV, VL, E
from open_operands import check

PL = ("DIV",VL,8)
LO = ("+",("*",2,E),0)
HI = ("+",("*",2,E),1)
OPS = {"+":"add","-":"sub","*":"mul","DIV":"ediv","MOD":"emod",
       "Min":"min","Max":"max","Abs":"abs","negate":"neg","ShiftSat":"shiftSat",
       "<<":"shl",">>":"shr","&":"and","|":"or","EOR":"xor",
       "IsEven":"even","not_bool":"lnot",">=":"ge","<":"less",
       "Ones":"ones","IsZeroBit":"isZero"}


def width(v):
    op,*xs = v
    if op=="Elem_read":
        return xs[2]
    if op in ("SignedSat","UnsignedSat","Sat","SatQ","X_read","P_read"):
        return xs[1]
    if op=="Ones":
        return xs[0]
    if op in ("LSL","LSR","ASR"):
        return width(xs[0])
    if op=="slice":
        check(xs[2]==0 and xs[1][0]=="-" and xs[1][2]==1,"invalid slice")
        return xs[1][1]
    raise ValueError("unknown width "+op)


def expression(v,step):
    def sub(x):
        return expression(x,step)
    if isinstance(v,int):
        return v
    op,*xs = v
    if op in ("arg","lane"):
        return v
    if op in OPS:
        return (OPS[op],*map(sub,xs))
    x = xs[0]
    if op=="Zeros":
        return 0
    if op=="Elem_read":
        vec,i,w = xs
        if vec==PREV:
            check(i==E and w==step,"cross-lane dependence")
            return PREV
        check(vec==("Zeros",VL) or vec[0]=="Z_read" and vec[2]==VL,"bad lane source")
        if vec[0]=="Zeros":
            return 0
        return "z",sub(vec[1]),sub(i),sub(w)
    if op in ("P_read","X_read"):
        return ("p" if op=="P_read" else "x"),sub(x),sub(xs[1])
    if op=="ActivePredicateElement":
        check(xs[1]==E and x[0]=="P_read" and x[2]==PL,"wrong predicate lane")
        return "active",sub(x),sub(xs[2]),E
    if op=="AnyActiveElement":
        return "any",sub(x),sub(xs[1]),VL
    if op in ("SInt","UInt","asl_Int"):
        return "integer",sub(x),sub(width(x)),sub(xs[1]) if op=="asl_Int" else int(op=="UInt")
    if op in ("SignedSat","UnsignedSat","Sat","SatQ"):
        return "sat",sub(x),sub(xs[1]),sub(xs[2]) if len(xs)==3 else int(op=="UnsignedSat")
    if op=="slice":
        return "bits",sub(x),sub(width(v))
    if op in ("LSL","LSR","ASR"):
        val,w = sub(x),sub(width(x))
        if op=="ASR":
            val = ("integer",val,w,0)
        return "bits",("shl" if op=="LSL" else "shr",val,sub(xs[1])),w
    if op=="not_vec":
        return "complement",sub(x),sub(width(x))
    if op=="PolynomialMult":
        return "poly",sub(x),sub(xs[1]),sub(width(x))
    if op=="Reverse" or op=="BitReverse":
        return "reverse",sub(x),sub(width(x)),sub(xs[1]) if op=="Reverse" else 1
    if op in ("BitCount","CountLeadingZeroBits","CountLeadingSignBits"):
        return {"BitCount":"pop","CountLeadingZeroBits":"clz","CountLeadingSignBits":"cls"}[op],sub(x),sub(width(x))
    if op=="ZeroExtend":
        return "bits",sub(x),sub(xs[1])
    if op=="Extend":
        return "bits",("integer",sub(x),sub(width(x)),sub(xs[2])),sub(xs[1])
    raise ValueError("unsupported term "+op)


def write(node,step,initialized):
    if node==PREV:
        check(initialized,"uninitialized preserved lane")
        return PREV
    tag,prev,i,w,v = node
    check(tag=="Elem_set","wrong accumulator update")
    val = expression(v,step)
    if i==E:
        check(w==step and prev==PREV,"wrong full lane store")
        return val
    check(step==("*",2,w) or w==("DIV",step,2),"half-width mismatch")
    half = expression(w,step)
    if prev!=PREV:
        check(i==HI and v==("Zeros",w) and prev[:4]==("Elem_set",PREV,LO,w),
              "wrong paired writes")
        return "pair",0,expression(prev[4],step),half
    check(initialized and i[:2]==("+",("*",2,E)),"wrong high or low half update")
    high = ("pair",val,PREV,half)
    if i==HI:
        return high
    check(i[2][0]=="arg","unexpected selector")
    return "cond",i[2],high,("pair",("shr",PREV,half),val,half)


def project(tree,params):
    dest, = [i for i,(name,*_) in enumerate(params) if name in ("d","dn","da")]
    size, = [i for i,(name,*_) in enumerate(params) if name=="esize"]
    check(params[0][0]=="VL","missing vector length")
    w = ("arg",size)
    def one(t):
        if t[0]=="if":
            key = t[1]
            a,b = one(t[2]),one(t[3])
            check(a[:2]==b[:2],"branch changes the iteration space")
            return a[0],a[1],("cond",expression(key,a[0]),a[2],b[2])
        events,init,bound,step,d,length = t[1]
        check(bound[:2]==("DIV",VL) and bound[2] in (w,("*",2,w)),"vector length mismatch")
        check(d==("arg",dest) and length==VL,"destination mismatch")
        check(init in (("Z_read",d,VL),("undefined",VL)),"unknown initializer")
        old = init[0]=="Z_read"
        return bound[2],old,write(step,bound[2],old)
    group,keep,expr = one(tree)
    return dest,size,group!=w,keep,expr
