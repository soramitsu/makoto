"""Emit a closed trace table for the Lean last-writer theorem."""
import json
from execution_writes_values import check,integer


def contracts(*xs):
    out = set()
    def record(x):
        if isinstance(x,tuple):
            if x and x[0]=="reply":
                out.add(x[1])
            for child in x:
                record(child)
    record(xs)
    return sorted(out)


def trace(values,kind):
    """Remove only a common outer ConditionPassed prerequisite."""
    gate = ("reply","condition")
    pieces = []
    for g,v in values:
        if g==gate:
            pieces.append((integer(1),v))
        elif g[:2]==("and",gate):
            pieces.append((g[2],v))
    check(not pieces or len(pieces)==len(values),"gate on only some alternatives")
    events = tuple(pieces) if pieces else values
    check("condition" not in contracts(kind,events),"nested condition")
    q,a = events[0]
    if q==integer(1):
        start,n = ("plain",a),1
    else:
        r,b = events[1]
        no = ("eq",q,integer(0))
        if r==no:
            start,n = ("pair",q,a,b),2
        else:
            u,d = events[2]
            check(r[:2]==("and",no) and u==("and",no,("eq",r[2],integer(0))),
                  "incomplete initialization")
            start,n = ("triple",q,a,r[2],b,d),3
    return bool(pieces),kind,start,events[n:]


class Proof:
    def __init__(self):
        self.refs = {}
        self.lines = [
            "import ExecutionWrites",
            "namespace NiuePay.ExecutionWrites",
            "set_option autoImplicit false",
            "set_option maxRecDepth 8192",
            "set_option maxHeartbeats 3000000",
            "",
        ]

    def bind(self,x):
        if x not in self.refs:
            term = self.emit(x)
            var = "e"+str(len(self.refs))
            self.lines.append(f"def {var} : Expr := {term}")
            self.refs[x] = var
        return self.refs[x]

    def emit(self,x):
        op,*args = x
        b = self.bind
        if op in ("bits","tag","num"):
            return f".num ({x[-1]})"
        if op=="field":
            return f".field ⟨{x[1]}, {x[2]}, by decide, by decide⟩"
        if op=="slice":
            return f".slice {x[1]} {x[2]} (by decide) {b(x[3])}"
        if op in ("join","signed","extend"):
            return f".{op} {x[1]} "+" ".join(map(b,x[2:]))
        if op=="reply":
            key,*items = args
            n = len(items)
            check(n<=5,"reply arity")
            items.extend([integer(0)]*(5-n))
            return ".oracle "+json.dumps(key)+f" {n} "+" ".join(map(b,items))
        if op=="if":
            return ".ite "+" ".join(map(b,args))
        op = {"and":"conj","or":"disj","zero_extend":"zero"}.get(op,op)
        return f".bin .{op} {b(x[1])} {b(x[2])}"

    def add(self,i,gated,kind,start,tail):
        k = "."+kind[0]
        if kind[0]=="bits":
            k += " "+self.bind(kind[1])
        elif kind[0]=="enum":
            k += " "+json.dumps(kind[1])
        s = "."+start[0]+" "+" ".join(map(self.bind,start[1:]))
        ws = ", ".join(f"⟨{self.bind(q)}, {self.bind(a)}⟩" for q,a in tail)
        row = f"⟨{str(gated).lower()}, {k}, {s}, [{ws}]⟩"
        self.lines.append(f"def t{i} : Trace := {row}")

    def output(self,programs,erasures):
        for i,row in enumerate(programs):
            self.add(i,*row)
        names = [f"t{i}" for i in range(len(programs))]
        self.lines.append("")
        pages = []
        for i in range(0,len(names),32):
            part = ", ".join(names[i:i+32])
            pages.append(f"page{i}")
            self.lines.append(f"def page{i} : List Trace := [{part}]")
        self.lines.append("def inventory : List Trace := "+" ++ ".join(pages))
        self.lines.append(f"theorem count : inventory.length = {len(names)} := by rfl")
        self.lines.append("#print axioms count")
        for i,proof in enumerate(sorted(erasures)):
            if proof==("fp16",):
                continue
            tag,w,tests = proof
            check(tag=="final","unknown erasure")
            prior = ", ".join(map(str,tests[:-1]))
            self.lines.append(f"theorem table{i} : exhaustive {w} [{prior}] {tests[-1]} = true := by decide")
            self.lines.append(f"#print axioms table{i}")
        self.lines.extend([
            "",
            "theorem covered (s : Frame) (t : Trace) (_h : t ∈ inventory)",
            "    (h : (!t.gated || s.passed) = true) :",
            "    ∃ j v, j < t.events.length ∧ ∀ c, observe s c t = some (j,v) :=",
            "  terminal s t h",
            "#print axioms covered",
            "end NiuePay.ExecutionWrites",
            "",
        ])
        return "\n".join(self.lines)
