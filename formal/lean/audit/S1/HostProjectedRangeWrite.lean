import HostProjectedRangeRead

/-! A let or a checked ticket can copy the bound of its operand.
    Other whole-slot writes forget it. Taking a field does not create
    a fresh scalar in an unrelated local. -/
namespace Makoto.S1.HostReserve.Projected.Ranges
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {c : Config Window} {stack : Spine Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Arg} {oracle : Heap.Oracle}
    {facts : Facts} {x : Int}

def written : StmtKind → Option Schema.Operand
  | .Let _ (.Use o) | .Let _ (.Coerce o) | .BoundsCheck _ o _ => some o
  | _ => none

def update (facts : Facts) (op : StmtKind) : Facts := fun i n =>
  if i ∈ Calls.whole op then (written op).any fun arg => reads facts arg n
  else facts i n

theorem writes {u : Full.Change} (ok : Calls.inside f s op = .ok u)
    (over : i ∈ Calls.whole op) (copy : written op = some o) :
    ∃ v t, readOperand s o = some (v,t) ∧ u.data.locals[i]? = some v := by
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  unfold written at copy
  split at copy <;> try contradiction
  all_goals
    cases copy
    simp only [Calls.whole,List.mem_singleton] at over
    subst i
  · simp only [Calls.inside,Full.perform,compute,bindOk,mustOk,pureOk,Prod.exists] at ok
    obtain ⟨v,t,hit,w,put,rfl⟩ := ok
    exact ⟨v,t,hit,Static.slotEq (Goal.assignSlot put).2⟩
  · simp only [Calls.inside,Full.perform,compute,bindOk,mustOk,pureOk,Prod.exists] at ok
    obtain ⟨v,t,hit,w,put,rfl⟩ := ok
    exact ⟨v,t,hit,Static.slotEq (Goal.assignSlot put).2⟩
  · simp only [Calls.inside,Full.perform,bindOk,mustOk,reqOk,Prod.exists] at ok
    obtain ⟨_,_,_,_,read,rest⟩ := ok
    split at rest <;> try contradiction
    rename_i j t eq
    cases eq
    simp only [bindOk,mustOk,reqOk,pureOk] at rest
    obtain ⟨_,_,_,_,w,put,rfl⟩ := rest
    exact ⟨_,_,read,Static.slotEq (t := w) (Goal.assignSlot put).2⟩

theorem localStep {u : Full.Change} (h : Valid s facts)
    (ok : Calls.inside f s op = .ok u) : Valid u.data (update facts op) := by
  intro l n x fact hit
  unfold update at fact
  split at fact
  · rename_i over
    simp only [Option.any_eq_true] at fact
    obtain ⟨arg,copy,seen⟩ := fact
    obtain ⟨v,t,read,atSlot⟩ := writes ok over copy
    rw [hit] at atSlot
    cases atSlot
    exact limit h seen read
  · rename_i apart
    exact h l n x fact (previous (Calls.insideStays apart ok) hit)

#print axioms writes
#print axioms localStep
end Makoto.S1.HostReserve.Projected.Ranges
