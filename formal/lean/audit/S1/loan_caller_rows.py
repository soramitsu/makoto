"""Construct the signed caller matrices and Lean proofs for both recognized loop forms.

Columns follow the binder order of LoanCallerSyntax. Array columns store
lengths. The constructor takes no statements, matrices or witness inputs.
"""
from __future__ import annotations

NEST = "start join rank guarded plus inner stay down done".split()
CHOICE = "start gateJoin gateRank guarded plus gateInner deadStay deadDown resume resumeDown gateDone".split()
KINDS = list(dict.fromkeys(NEST + CHOICE))
RANK = {"rank", "gateRank", "down", "resumeDown"}
RET = {"done", "gateDone"}
# Single contradiction rows still require a source proof. For example,
# the two tests of x2_left cannot give different answers on the dead path.
DIRECT = {
    "guarded": "exact of_decide_eq_true (h14.symm.trans h15)",
    "join": "exact h29",
    "gateJoin": "exact h34 h32",
    "stay": "exact h29",
    "deadStay": "exact h34",
    "deadDown": "exact absurd (h37.symm.trans h38) (by rw [h31.symm,h32]; decide)",
}


def binders(k):
    """Name each printed column in order, including ignored array arguments."""
    names = "n arr copy init left total"
    if k == "start":
        return names.split()
    names += " head a b test"
    if k in RET:
        return (names + " endcopy final").split()
    if k == "guarded":
        return names.split()
    names += " ret step array temp x"
    if k == "plus":
        return names.split()
    names += " incr y"
    if k in CHOICE:
        names += " relay sent check"
    if k in ("join", "rank", "gateJoin", "gateRank", "stay", "down", "deadStay", "deadDown"):
        names += " nested outer inner"
    if k in ("join", "rank", "gateJoin", "gateRank"):
        names += " innercopy moved tag merged"
    return names.split()


ARRAYS = set("arr copy init head endcopy final step array relay sent nested innercopy moved merged".split())


def build(k):
    """Emit full rows in the order checked by the direct linear profile.

    A row represents offset + sum(coefficient * variable) >= 0.
    Equalities add both directions. Lengths have a nonnegative domain.
    """
    if k not in KINDS:
        raise ValueError("unrecognized counter rule")
    names = binders(k)
    if len(set(names)) != len(names):
        raise ValueError("repeated binder")

    def row(offset=0, **terms):
        if not terms.keys() <= set(names):
            raise ValueError("unknown column")
        return [offset] + [terms.get(name, 0) for name in names]

    if k in DIRECT:
        return names, [[row(-1)]]
    active = [row(**{name: 1}) for name in reversed(names) if name in ARRAYS]

    def same(offset=0, **terms):
        v = row(offset, **terms)
        active.extend([v, [-x for x in v]])

    def under(offset, **terms):
        # Equality is refuted in strict order. The second path first
        # assumes that the left disjunct failed.
        return [active + [row(offset-1, **terms)],
                active + [row(-offset, **{j: -a for j,a in terms.items()}),
                          row(-offset-1, **{j: -a for j,a in terms.items()})]]

    active.extend([row(255,n=-1), row(n=1)])
    same(arr=1,copy=-1)
    same(copy=1,init=-1)
    same(n=1,left=-1)
    active.extend([row(255,left=-1), row(left=1)])
    same(total=-1)
    active.append(row(65535,total=-1))
    if k == "start":
        return names, under(0,n=1,left=-1,total=-1)
    active.extend([row(255,a=-1), row(a=1)])
    if k in RANK:
        active.append(row(a=-1,x=1))
    active.extend([row(65535,b=-1), row(b=1)])
    same(n=1,a=-1,b=-1)
    if k in RET:
        active.extend([row(-1,test=-1), row(a=-1)])
        same(head=1,endcopy=-1)
        same(endcopy=1,final=-1)
        return names, under(0,n=1,b=-1)
    active.extend([row(-1,a=1), row(test=1), row(255,ret=-1), row(ret=1)])
    same(head=1,step=-1)
    same(-1,a=1,ret=-1)
    same(step=1,array=-1)
    same(ret=1,temp=-1)
    same(temp=1,x=-1)
    active.extend([row(255,x=-1), row(x=1)])
    if k == "plus":
        return names, [active + [row(-2,b=-1)], active + [row(1,b=1), row(-65535,b=1)]]
    same(1,b=1,incr=-1)
    active.extend([row(65535,incr=-1), row(incr=1)])
    same(incr=1,y=-1)
    active.extend([row(65535,y=-1), row(y=1)])
    if k in CHOICE:
        same(array=1,relay=-1)
        same(relay=1,sent=-1)
        if k in ("resume", "resumeDown"):
            active.extend([row(-1,check=-1), row(x=-1)])
        else:
            active.extend([row(-1,x=1), row(check=1)])
    if k == "down":
        active.extend([row(-1,n=1), row(outer=1), row(-1,inner=-1), row(x=-1)])
    if k in RANK:
        same(n=1,x=-1,y=-1)
        return names, [active]
    return names, under(0,n=1,x=-1,y=-1)

NS = "Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller"
HEADER = """namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
open Lengths.SourceValues (Octet ValidPair)
open MakotoPkg.m_main (T_Pair)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000"""


def source(module, body):
    return f"import LoanCaller{module}\n\n{HEADER}\n\n{body.strip()}\nend {NS}\n"


def table():
    defs = []
    for k in KINDS:
        _, rows = build(k)
        defs.append(f"def rows_{k} : Signed := {rows!r}")
    defs.append("\ndef width : Rule → Nat")
    defs.extend(f"  | .{k} => {len(binders(k))}" for k in KINDS)
    defs.append("\ndef matrices : Rule → Signed")
    defs.extend(f"  | .{k} => rows_{k}" for k in KINDS)
    defs.append("""
def sent (r : Rule) : Makoto.S1.Bridge.LoanGoals.LoanWeights.Prepared :=
  some (width r,Prefix.concrete (matrices r))

def Run (r : Rule) (ws : List Weights) :=
  Step.InRange ws ∧ ShortWire.verify 8192 (sent r) ws = some ()

def Unreachable (r : Rule) :=
  ∀ xs, List.length xs = width r →
    TranslateRoots.Refutes xs (Prefix.concrete (matrices r))

theorem refutation {r : Rule} {ws : List Weights} (verified : Run r ws) :
    Unreachable r := by
  intro xs size
  exact Sparse.refutes Makoto.S1.CoreVC.Native.Example.kernel verified.2 rfl verified.1 xs size

#print axioms refutation""")
    return source("Syntax", "\n".join(defs))


def hypotheses(k):
    return dict(start=9, guarded=15, plus=23, done=18, gateDone=18,
                join=40, rank=41, inner=27, stay=33, down=34, gateJoin=45, gateRank=46,
                gateInner=32, deadStay=38, deadDown=39, resume=32, resumeDown=33)[k]


def assigned(k, v):
    """Pick a refuted assignment using the branch's original scalar inputs.

    Length constraints agree at two. Active guards use zero for true
    and minus one for false. Unconstrained slots may take zero.
    """
    if v in ARRAYS:
        return "2"
    if v == "test":
        return "-1" if k in RET else "0"
    if v == "check":
        return "-1" if k in ("resume", "resumeDown") else "0"
    if v == "inner" and k == "down":
        return "-1"
    if v in ("outer", "inner", "tag"):
        return "0"
    return v


def proof(k):
    """Convert a failed source implication to a satisfying branch assignment."""
    intro = " ".join(binders(k) + ["h" + str(i+1) for i in range(hypotheses(k))])
    spec = f"theorem valid_{k} "
    spec += "(_no" if k in DIRECT else "(no"
    lines = [spec + f" : Unreachable .{k}) : Form .{k} := by", "  intro " + intro]
    if k in DIRECT:
        lines.append("  " + DIRECT[k])
    else:
        xs = ",".join(assigned(k,s) for s in binders(k))
        lines.append(f"  have reject := no [{xs}] rfl")
        lines.append(f"  simp only [matrices,rows_{k},Prefix.concrete,List.map_cons,List.map_nil] at reject")
        if k != "start":
            if k in RET:
                lines.append("  have testOff : a ≤ 0 := by simpa using h14.symm.trans h15")
            else:
                lines.append("  have testOn : a > 0 := of_decide_eq_true (h14.symm.trans h15)")
        if k == "down":
            lines.append("  have npos : n > 0 := of_decide_eq_true (h30.symm.trans h31)")
            lines.append("  have xzero : x ≤ 0 := by simpa using h32.symm.trans h33")
        if k in ("gateInner", "gateRank"):
            lines.append("  have xpos : x > 0 := of_decide_eq_true (h31.symm.trans h32)")
        if k in ("resume", "resumeDown"):
            lines.append("  have xzero : x ≤ 0 := by simpa using h31.symm.trans h32")
        if k in RANK:
            lines.extend(["  refine ⟨h11.1,?_⟩","  apply Int.lt_of_not_ge", "  intro failed"])
            branches = [0]
        elif k == "plus":
            lines.append("  constructor <;> apply Int.le_of_not_gt <;> intro failed")
            branches = [0, 1]
        else:
            lines.append("  apply Int.le_antisymm <;> apply Int.le_of_not_gt <;> intro failed")
            branches = [1, 0]
        for i in branches:
            ind = "  " if k in RANK else "  · "
            arg = "List.mem_cons_self" if i == 0 else "(List.mem_cons_of_mem _ List.mem_cons_self)"
            lines.extend([ind+"apply reject _ "+arg," "*len(ind)+"simp (config := {maxSteps := 500000}) [Passes,Prefix.rowOf,value,dot]",
                          " "*len(ind)+"omega"])
    lines.append(f"#print axioms valid_{k}")
    text = "\n".join(lines)
    return text if k == "gateRank" else text.replace(" (config := {maxSteps := 500000})","")


def modules():
    rules = {f"LoanCallerRule{i}": source("Rows", proof(k)) for i, k in enumerate(KINDS)}
    return {"LoanCallerRows": table(), **rules}


def applications():
    """Link each generated problem to the original canonical file and checked run."""
    out = {}
    for n, rules, table, ns in ((27,NEST,"firstTable",""),(29,CHOICE,"latestTable","Released.")):
        for j in range(0, len(rules), 2):
            lines = []
            for pos,k in enumerate(rules[j:j+2],17+j):
                name = f"row{n}_{pos}"
                issuer = "Second" if n == 27 else "Third"
                lines.append(f"""theorem {name} :
    Charge .{k} {table}.stream {table}.plan {pos-1} ∧
    matrices .{k} = {ns}observed{pos} ∧ sent .{k} = {ns}sent{pos} := by
  refine ⟨⟨?_,?_,?_⟩,rfl,rfl⟩
  · core_refl
  · core_refl
  · exact replay (file := Sequence.Certificates.Link.Combined.{issuer}.file{pos}) rfl
      Sequence.Certificates.Link.Combined.{issuer}.decoded{pos} rfl (by decide +kernel)
      Makoto.S1.Bridge.LoanGoals.LoanWeights.{ns}run{pos}
#print axioms {name}""")
            out[f"LoanCallerCharge{n}_{17+j}"] = source("Reader","\n\n".join(lines))
    return out


def all_files():
    return {**modules(), **applications()}
