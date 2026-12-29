import HostCellEntryReturned

/-! Every successful recording determines two independent lower
    bounds. A return pays through the last tick. A synchronization
    request needs room for one further tick at the boundary. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

variable {u : Raw.Budget} {z : Raw.Config Raw.Window} {v : HostBox.Memory obs}
    {m : Nat}

namespace Transcript

variable {rs : Machine.Tape obs} {i : Nat} {r : Report obs}

def required (r : Report obs) : Nat :=
  r.ctrl.ticks + if r.result.isNone then 1 else 0

theorem minimal (ok : capture p a = some r) (same : agrees rs r.log)
    (small : n < r.length) (m i : Nat) (o : Heap.Oracle) :
    Limited p (recap (adjust a rs o i n) m) := by
  let high := max a.budget.steps m
  have extended := longer ok (Nat.le_max_left a.budget.steps m)
  obtain ⟨_,_,_,f,c,t,ready,run⟩ := captured extended
  have short := run rs same o i n
  simp only [Verdict,small,ite_true] at short
  have boot : Boot p (adjust (recap a high) rs o i n) f c t := ready
  exact lower (a := adjust (recap a high) rs o i n) boot (Nat.le_max_right a.budget.steps m) short

theorem both (ok : capture p a = some r) (same : agrees rs r.log) (o : Heap.Oracle) (i n m : Nat) :
    ∃ f c t, Boot p a f c t ∧
      let init := adjust a rs o i n
      let request := recap init m
      if r.length ≤ n ∧ required r ≤ m then
        Matches r rs i (HostBox.start init f t).stock (enter p request) (HostReserve.enter p request)
      else Limited p request := by
  obtain ⟨_,_,_,f,c,t,ready,run⟩ := captured ok
  refine ⟨f,c,t,ready,?_⟩
  dsimp only
  by_cases short : n < r.length
  · rw [if_neg (by omega)]
    exact minimal ok same short m i o
  have h := run rs same o i n
  simp only [Verdict,short,ite_false,Matches] at h
  simp only [Matches,Nat.le_of_not_gt short,true_and,required]
  cases result : r.result with
  | some value =>
    rw [result] at h
    simp only [Option.isNone_some,Bool.false_eq_true,ite_false,Nat.add_zero]
    have boot : Boot p (adjust a rs o i n) f c t := ready
    exact returned boot h.2 m
  | none =>
    rw [result] at h
    obtain ⟨g,z,y,opened⟩ := open_iff.mp h.1
    simp only [Option.isNone_none,ite_true]
    split
    · rename_i room
      have arrive := recapped opened room
      exact ⟨open_iff.mpr ⟨_,_,_,arrive⟩,arrive.issued.2.2⟩
    · rename_i late
      exact lateClock opened (show m ≤ r.ctrl.ticks by omega)

#print axioms minimal
#print axioms both

end Transcript

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
