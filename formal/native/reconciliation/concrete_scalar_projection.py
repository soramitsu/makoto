"""Produce executable Lean commands from jointly read back integer programs."""
from open_operands import check
from concrete_scalar_trials import CONSTANTS

UNARY = {"SInt":"sign","UInt":"unsign","Real":"unsign","Bit":"bit","not_vec":"invert",
         "not":"negateBool","Abs":"abs","Zeros":"zeros","undef":"zeros"}
BINARY = {"+":"plus","-":"sub","*":"mul","DIV":"div","MOD":"mod","wireDiv":"quot",
          "<<":"shl",">>":"shr","Min":"smaller","Max":"larger","==":"eq","!=":"ne",
          "<":"lt","<=":"le",">=":"ge","andThen":"conj","orElse":"disj","@":"cat",
          "&":"band","|":"bor","EOR":"bxor","SignExtend":"sx","ZeroExtend":"zx",
          "Replicate":"repeatBit"}


def expr(x):
    if type(x)==str: return f"(num {CONSTANTS[x]})"
    if type(x)==int: return f"(num ({x}))"
    op,*args = x
    if op in ("arg","reply"): return f"(_c.{op} {args[0]})"
    if op=="index": return f"(num (_c.idx {args[0]}))"
    if op in ("carry","exit"): return f"(_c.cell {args[0]} {args[1]})"
    if op=="field": return f"(Value.field {expr(args[0])} {args[1]})"
    a = list(map(expr,args))
    if op=="ite": return f"(if Value.truth {a[0]} then {a[1]} else {a[2]})"
    if op in UNARY and len(a)==1: return f"(unary _a .{UNARY[op]} {a[0]})"
    if op in BINARY and len(a)==2: return f"(binary _a .{BINARY[op]} {a[0]} {a[1]})"
    if op=="slice": return "(slice _a "+" ".join(a)+")"
    if op=="update": a.insert(1,a[1])
    if op in ("update","with"): return "(insert _a "+" ".join(a)+")"
    raise ValueError("unmodeled expression "+str(x))


def flag(s):
    check(s in {"zPSTATE.z"+f for f in ("N","Z","C","V","GE","Q")},"wrong flag")
    return "."+s.removeprefix("zPSTATE.z").lower()


def row(r):
    op,k,*a = r
    if op=="branch":
        return f"(.branch (fun _a _c => {expr(k)}) {block(a[0])} {block(a[1])})"
    if op=="loop":
        lo,hi,step,init,body,end = a
        check(lo==0 and step==1,"loop limits")
        def group(vs): return "(fun _a _c => #["+", ".join(map(expr,vs))+"])"
        return (f"(.loop {k} (fun _a _c => {expr(lo)}) (fun _a _c => {expr(hi)}) "+
                f"{group(init)} {block(body)} {group(end)})")
    if op=="read":
        text = "ret (num 0)" if a[0]=="zSPESampleInFlight" else "loadFlag _a _b "+flag(a[0])
    elif op=="write":
        return f"(.action none (fun _a _c _b => store (.flag {flag(k)}) {expr(a[0])}))"
    elif op=="call":
        helper = "require" if a[0]=="assert" else a[0]
        text = f"invoke _a _b .{helper} ["+", ".join(map(expr,a[1]))+"]"
    else: raise ValueError("unknown action "+op)
    return f"(.action (some {k}) (fun _a _c _b => {text}))"


def block(code):
    return "(.seq "+"\n    (.seq ".join(map(row,code))+" .skip"+")"*len(code) if code else ".skip"


def parameters(params):
    names = [p[0] for p in params]
    result = []
    for _,_,s,t in params:
        if t=="sbits": result.append(f".dynamic {names.index('datasize')}")
        elif t=="uint64_t": result.append(f".bits {int(s[5:-1])}")
        elif t in ("sail_int","int64_t"): result.append(".signed64")
        else: result.append(".plain")
    return "#["+", ".join(result)+"]"


def lean(targets,programs):
    lines = ["import ConcreteScalarFrame","","namespace NiuePay.ConcreteScalar",""]
    for name,params in targets.items():
        lines.extend([f"def {name} : Target := ⟨{parameters(params)},","    "+block(programs[name])+"⟩",""])
    lines.extend(["def table : Array Target := #[",",\n".join("  "+k for k in targets)+"]","",
                  f"theorem tableSize : table.size = {len(targets)} := by rfl","",
                  "theorem projected (i : Fin table.size) (r : Frame) :",
                  "    sourceOutcome table[i] r = targetOutcome table[i] r := postState _ _","",
                  "#print axioms projected","#print axioms tableSize",
                  "end NiuePay.ConcreteScalar",""])
    return "\n".join(lines)
