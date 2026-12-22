"""Print separately extracted trees and tie each transfer to its global offset."""
from open_operands import check

HEADER = """import InnerJoinRows
import EffectA32Runtime
namespace NiuePay.EffectA32
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536
noncomputable section"""

TRAILER = """
theorem wiring : generatedBank = sourceBank := by rfl
theorem domain : sourceBank.length = 1280 ∧ sourceBank.countP (· != 0) = 1025 := by
  decide +kernel

theorem volume : inventory.length = 146 := by rfl

def label (t : Ticket) : InnerJoin.Label := ⟨t.decoder,0,t.target,true⟩

def increasing : Nat → List Ticket → Bool
  | _, [] => true
  | first, t::ts => decide (first ≤ t.ordinal) && increasing t.ordinal ts

def gather {α : Type} : List α → Nat → List Ticket → List (Option α)
  | _, _, [] => []
  | xs, i, t::ts =>
    let ys := xs.drop (t.ordinal-i)
    ys.head? :: gather ys t.ordinal ts

theorem gathered {α : Type} (xs : List α) (ts : List Ticket) (i : Nat)
    (h : increasing i ts = true) :
    gather (xs.drop i) i ts = ts.map (fun t => xs[t.ordinal]?) := by
  induction ts generalizing i with
  | nil => rfl
  | cons t ts ih =>
    simp only [increasing,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [gather,List.drop_drop,Nat.add_sub_of_le h.1,List.head?_eq_getElem?,
      List.getElem?_drop,Nat.add_zero,List.map,ih _ h.2]

theorem linear : increasing 0 inventory = true := by decide +kernel

theorem labels :
    inventory.map (fun t => (InnerJoin.labels InnerJoin.inventory)[t.ordinal]?) =
    inventory.map (fun t => some (label t)) := by
  rw [← gathered _ _ _ linear]
  rfl

theorem programs :
    inventory.map (fun t => OrderedSites.rows[t.ordinal]?) =
    inventory.map (fun t => some (true,t.program.val)) := by
  rw [← gathered _ _ _ linear]
  rfl

theorem bodies : inventory.map Ticket.generated = inventory.map Ticket.source := by rfl

theorem selected_call (t : Ticket) (mem : t ∈ inventory) (i : Input)
    (ok : OperandSites.atCall t.site i.r) :
    (InnerJoin.labels InnerJoin.inventory)[t.ordinal]? = some (label t) ∧
    OrderedSites.rows[t.ordinal]? = some (true,t.program.val) ∧
    handler (fromC generatedBank) i t ok true = handler (fromSail sourceBank) i t ok false :=
  ⟨List.map_inj_left.mp labels t mem, List.map_inj_left.mp programs t mem,
    compose _ _ wiring t (List.map_inj_left.mp bodies t mem) i ok⟩

theorem completed (t : Ticket) (mem : t ∈ inventory) (i : Input)
    (ok : OperandSites.atCall t.site i.r) (yes : EntryCondition.holds i.r.flags = true)
    (es : List (Event Nat)) (s : Frame)
    (hit : handler (fromSail sourceBank) i t ok false = some (es,s)) :
    handler (fromC generatedBank) i t ok true = some (es,s) ∧
    (∀ e ∈ es, valid (fromSail sourceBank) e = true) ∧
    s = es.foldl (applyEvent i) (initial i) ∧
    ∃ vs, t.slots.length = vs.length ∧
      ∀ c, OperandSites.evaluate t.site i.r ok c = some (.invoke vs) := by
  obtain ⟨vs,h,hs⟩ := taken sourceBank t i ok yes
  obtain ⟨len,safeTrace,frame⟩ := safe _ _ _ _ _ _ _ (hs.symm.trans hit)
  exact ⟨(selected_call t mem i ok).2.2.trans hit,safeTrace,frame,vs,len,h⟩

theorem user_call (t : Ticket) (mem : t ∈ inventory) (i : Input)
    (ok : OperandSites.atCall t.site i.r) (patched : Bool) :
    user patched i (handler (fromC generatedBank) i t ok true) =
      user patched i (handler (fromSail sourceBank) i t ok false) :=
  congrArg (user patched i) (selected_call t mem i ok).2.2

theorem user_return (t : Ticket) (mem : t ∈ inventory) (i : Input)
    (ok : OperandSites.atCall t.site i.r) (patched : Bool)
    (es : List (Event Nat)) (post : UserState)
    (hit : user patched i (handler (fromSail sourceBank) i t ok false) = .returned es post) :
    user patched i (handler (fromC generatedBank) i t ok true) = .returned es post ∧
    (∀ e ∈ es, exceptionRequest e = false) ∧
    (patched = false → ∀ e ∈ es, overshift e = false) :=
  ⟨(user_call t mem i ok patched).trans hit,permitted _ _ _ _ _ hit⟩

#print axioms user_call
#print axioms user_return
#print axioms wiring
#print axioms domain
#print axioms volume
#print axioms gathered
#print axioms linear
#print axioms labels
#print axioms programs
#print axioms bodies
#print axioms selected_call
#print axioms completed
end
end NiuePay.EffectA32
"""


def slot(name,bound):
    return {"imm32":".bits 32","carry":".bits 1","shift_t":".kind",
            "setflags":".flag"}.get(name,f".integer {bound}")


def expr(e):
    if type(e) is int:
        return f"(.lit {e})"
    k,*xs = e
    if k=="arg":
        return f"(.arg {xs[0]})"
    if k in ("inv","bor","band","xor"):
        if k=="inv":
            xs.append(0)
        k = "logic ."+k
    if k in ("shift","shiftC","adc","nzcv"):
        k = {"shift":"shift false","shiftC":"shift true",
             "adc":"adc false","nzcv":"adc true"}[k]
    if k in ("signed","slice","pack"):
        k += " "+" ".join(map(str,xs[:-1] if k!="pack" else xs[:1]))
        xs = xs[-1:] if not k.startswith("pack ") else xs[1:]
    return "(."+k+"".join(" "+expr(x) for x in xs)+")"


def event(e):
    k,*xs = e
    if k=="flag":
        k += " "+str(xs.pop(0))
    return "."+k+"".join(" "+expr(x) for x in xs)


def tree(p):
    if p[0]=="finish":
        return "(.finish ["+", ".join(map(event,p[1]))+"])"
    check(p[0]=="branch","bad path")
    return f"(.branch {expr(p[1])}\n    {tree(p[2])}\n    {tree(p[3])})"


def program(rows,calls,banks):
    out = [HEADER]
    for name,bank in zip(("source","generated"),banks,strict=True):
        # Bit 198 distinguishes valid all-zero LSL/LSR results from rejected shifts.
        packed = [(1 << 198) + sum(n << (6*i) for i,n in enumerate(xs)) if xs else 0
                  for row in bank for xs in row]
        out.append("def "+name+"Bank : List Nat := [\n  "+
                   ",\n  ".join(",".join(map(str,packed[i:i+8])) for i in range(0,len(packed),8))+"]")
    refs = {}
    for j,r in enumerate(rows):
        refs[r["target"]] = j
        formals = [slot(p[0],n) for p,n in zip(r["parameters"],r["limits"],strict=True)]
        out.append(f'def slots{j} : List Slot := ['+",".join(formals)+"]")
        for name in ("source","generated"):
            out.append(f'def {name}{j} : Tree :=\n  '+tree(r[name]))
    entries = []
    for ordinal,decoder,i,target,index,*_ in calls:
        check(i==0,"unexpected non-singleton call")
        j = refs[target]
        entries.append(f'  ⟨{ordinal},"{decoder}","{target}",⟨{index},by decide⟩,'
                       f'slots{j},source{j},generated{j}⟩')
    out.append("def inventory : List Ticket := [\n"+",\n".join(entries)+"]")
    out.append(TRAILER)
    return "\n".join(out)
