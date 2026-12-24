"""Emit shared expression subtrees and two independently built effect programs."""
from open_operands import check


class Rows:
    def __init__(self):
        self.exprs = {}
        self.symbols = {}
        self.actions = {}
        self.lines = []

    def symbol(self,key):
        return f"(.atom {self.symbols.setdefault(key,len(self.symbols))})"

    def expr(self,q):
        if q in self.exprs:
            return self.exprs[q]
        if type(q)!=tuple:
            body = self.symbol(("constant",q))
        elif q[0] in ("budget","carry","exit","reply","arg","index"):
            body = self.symbol(q)
        elif q[0] in ("ite","andThen","orElse"):
            if q[0]=="ite":
                _,test,yes,no = q
            elif q[0]=="orElse":
                test,yes,no = q[1],"true",q[2]
            else:
                test,yes,no = q[1],q[2],"false"
            body = f"(.choose {self.expr(test)} {self.expr(yes)} {self.expr(no)})"
        else:
            check(isinstance(q[0],str),"malformed expression")
            body = self.symbol(("operation",q[0],len(q)-1))
            for operand in q[1:]:
                body = f"(.app {body} {self.expr(operand)})"
        var = f"e{len(self.exprs)}"
        self.exprs[q] = var
        self.lines.append(f"def {var} : Expr := {body}")
        return var

    def vector(self,args):
        return "["+",".join(map(self.expr,args))+"]"

    def step(self,e):
        op = e[0]
        if op=="branch":
            _,q,x,y = e
            return f"(.cond {self.expr(q)} {self.block(x)} {self.block(y)})"
        if op=="loop":
            _,fid,lo,hi,inc,before,body,after = e
            check(inc in (1,-1) and len(before)==len(after),"loop arity")
            return (f"(.loop {fid} {str(inc==1).lower()} {self.expr(lo)} {self.expr(hi)} "
                    f"{self.vector(before)} {self.block(body)} {self.vector(after)})")
        if op=="call":
            key,args = e[:3],e[3]
        elif op=="write":
            key,args = e[:2],e[2:]
        elif op=="read":
            key,args = e,()
        else:
            check(op in ("throw","cutoff"),"action tag")
            key,args = e[:1],e[1:]
        n = self.actions.setdefault(key,len(self.actions))
        return f"(.action {n} {self.vector(args)})"

    def block(self,xs):
        out = ".skip"
        for x in reversed(xs):
            s = self.step(x)
            out = s if out==".skip" else f"(.seq {s} {out})"
        return out


def generate(pairs):
    r = Rows()
    refs = {}
    groups = []
    statements = []
    cells = []
    for k,(src,dst) in sorted(pairs.items()):
        if (src,dst) not in refs:
            j = len(refs)
            refs[src,dst] = j
            statements.append(f"def p{j} : Pair := ⟨{r.block(src)},\n  {r.block(dst)}⟩")
        cells.append(f'("{k}",p{refs[src,dst]})')
    header = """import EffectProgram
namespace NiuePay.EffectProgram
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
abbrev Entry := String × Pair
def source (r : Entry) := r.2.sail
def target (r : Entry) := r.2.c
"""
    lines = [header]+r.lines+statements
    for i in range(0,len(cells),48):
        name = "rows"+str(i)
        lines.append("def "+name+" : List Entry := ["+",\n  ".join(cells[i:i+48])+"]")
        lines.append(f"theorem {name}_ok : {name}.map target = {name}.map source := by rfl")
        groups.append(name)
    lines.append("def batches := ["+", ".join(groups)+"]")
    lines.append("theorem complete : batches.flatten.map target = batches.flatten.map source := by")
    lines.append("  simp only [List.map_flatten,batches,List.map_cons,List.map_nil,\n    "+
                 ",".join(g+"_ok" for g in groups)+"]")
    lines.append("""theorem verified {A B S T : Type} {s : Model A S} {c : Model B T}
    {value : B → A} {state : T → S} (law : Models s c value state)
    (name : String) (p : Pair) (h : (name,p) ∈ batches.flatten) (t : T) :
    project state (run c p.c t) = run s p.sail (state t) :=
  pair law p (List.map_inj_left.mp complete _ h) t

#print axioms complete
#print axioms verified
end NiuePay.EffectProgram
""")
    return "\n".join(lines),list(r.symbols),list(r.actions),len(refs),len(r.exprs)
