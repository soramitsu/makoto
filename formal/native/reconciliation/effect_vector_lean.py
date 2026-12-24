"""Emit independent normalized programs and their ordered site labels."""
import json
from open_operands import check

INTRO = """import VectorEffect
namespace NiuePay.VectorEffect
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
noncomputable section
"""

BODY = """
structure Binding where
  decoder : String
  localIndex : Nat
  target : Target
  program : Nat

def Binding.label (b : Binding) := (b.decoder,b.localIndex,b.target.name)

def labelOf (t : Option Binding) (l : InnerJoin.Label) :=
  t.map fun _ => (l.decoder,l.ordinal,l.target)

def cellOf (t : Option Binding) (r : Bool × Nat) :=
  t.map fun _ => r

def exitOf (t : Option Binding) (e : InnerReturns.Exit) :=
  t.map fun _ => InnerExitIndex.unchecked e

def sized (o : Option Binding) :=
  match o with
  | none => true
  | some b => b.target.arity == arity b.program
"""

END = """
theorem targetsCount : targets.length = NUMTARGETS := by rfl
theorem coverage : bindings.length = 11235 ∧ (bindings.filterMap id).length = NUMCALLS :=
  by exact ⟨rfl,rfl⟩
theorem arguments : ((bindings.filterMap id).map (fun x => x.target.arity)).sum = NUMSLOTS :=
  by rfl

theorem correctArity : (List.range 4817).map arity =
    OperandCorpus.programs.map (fun p => p.2.length) := by rfl

theorem sizes : bindings.all sized = true := by decide +kernel

theorem labels :
    bindings.map (Option.map Binding.label) =
      List.zipWith labelOf bindings (InnerJoin.labels InnerJoin.inventory) := by rfl

theorem positions :
    bindings.map (Option.map (fun b => (false,b.program))) =
      List.zipWith cellOf bindings OrderedSites.rows := by rfl

theorem pending :
    bindings.map (Option.map (fun _ => false)) =
      List.zipWith exitOf bindings InnerExitIndex.exits := by rfl

#print axioms targetsCount
#print axioms coverage
#print axioms arguments
#print axioms correctArity
#print axioms sizes
#print axioms labels
#print axioms positions
#print axioms pending
end
end NiuePay.VectorEffect
"""


class Render:
    def __init__(self,lines,name):
        self.lines,self.name,self.keys = lines,name,{}

    def expression(self,v):
        if v in self.keys:
            return self.keys[v]
        if type(v)==int:
            rhs = ".lit "+str(v)
        elif v[0]=="arg":
            rhs = ".param "+str(v[1])
        elif v[0] in ("previous","lane"):
            rhs = "."+v[0]
        else:
            op,*xs = v
            check(len(xs)<=3,"arity exceeds three")
            terms = [self.expression(x) for x in xs+[0]*(3-len(xs))]
            rhs = f".node .{op} "+" ".join(terms)
        key = self.name+str(len(self.keys))
        self.keys[v] = key
        self.lines.append(f"def {key} : Expr := {rhs}")
        return key

    def plan(self,p):
        d,w,wide,old,x = p
        return f"⟨{d},{w},{str(wide).lower()},{str(old).lower()},{self.expression(x)}⟩"


def render(rows,calls,programs):
    out = [INTRO]
    source = Render(out,"source")
    generated = Render(out,"c")
    ids = {}
    def blocks(name,kind,items):
        pages = []
        for n in range(0,len(items),96):
            pages.append(name+str(n))
            out.append(f"def {name}{n} : List ({kind}) := ["+",".join(items[n:n+96])+"]")
        out.append(f"def {name} := ["+",".join(pages)+"].flatten")
    for row in rows:
        k = row["target"]
        key = "target"+str(len(ids))
        ids[k] = key
        left,right = source.plan(row["source"]),generated.plan(row["emitted"])
        out.append(f'def {key} : Target := ⟨{json.dumps(k)},{len(row["parameters"])},'
                   f'{left},{right},rfl,rfl⟩')
    blocks("targets","Target",list(ids.values()))
    check(len(programs)==4817 and all(len(fs)<16 for _,fs in programs),"arity layout")
    magic = sum(len(fs)<<(4*i) for i,(_,fs) in enumerate(programs))
    out.append(f"def arity (i : Nat) : Nat := ((0x{magic:x} : Nat) >>> (4*i)) &&& 15")
    out.append(BODY)
    table = ["none"]*11235
    for n,key,ordinal,target,p,*_ in calls:
        check(table[n]=="none","duplicate site")
        table[n] = f'some ⟨{json.dumps(key)},{ordinal},{ids[target]},{p}⟩'
    blocks("bindings","Option Binding",table)
    slots = sum(len(programs[r[4]][1]) for r in calls)
    out.append(END.replace("NUMTARGETS",str(len(rows))).replace("NUMCALLS",str(len(calls)))
               .replace("NUMSLOTS",str(slots)))
    return "\n".join(out)
