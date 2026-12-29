import HostTaskClockDeny

/-! Replay each ordinary segment between the conversion and the next copy.
    The final tick is an exact threshold, including intervening uncharged
    transitions. A shorter clock cannot select a different copy. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

open Mutex.Accept
variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {s : Setup}
    {x : Delivery} {u : Mutex.Start} {b : Raw.Budget} {n : Nat}

variable {big : Raw.Budget} {ops : List Nat} {charge : Again.Increment}

theorem segment (ran : Again.ordinary b p ops q = some u) (depth : big.depth = b.depth)
    (began : q.ctrl.ticks ≤ big.steps) :
    q.ctrl.ticks ≤ u.ctrl.ticks ∧ Again.ordinary big p ops q =
      if u.ctrl.ticks ≤ big.steps then some u else none := by
  simp only [Again.ordinary,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Option.pure_def,Option.some.injEq] at ran
  obtain ⟨f,slot,_,used,_,path,_,free,rfl⟩ := ran
  obtain ⟨mono,next⟩ := replayAt path depth began
  refine ⟨mono,?_⟩
  simp only [Bool.and_eq_true,beq_iff_eq] at free
  split <;> rename_i fits <;> simp [Again.ordinary,slot,used,next,guard,free.1,free.2,fits]

private theorem ordered (path : Again.Returns p b q ops u) : q.ctrl.ticks ≤ u.ctrl.ticks := by
  induction path with
  | atEnd => exact Nat.le_refl _
  | @step q t w xs _ move _ ih =>
    exact Nat.le_trans (segment move (big := {b with steps := q.ctrl.ticks}) rfl (Nat.le_refl _)).1 ih

private theorem ends (path : Again.Returns p b q ops u) (start : q.ctrl.ticks ≤ b.steps) :
    u.ctrl.ticks ≤ b.steps := by
  induction path with
  | atEnd => exact start
  | step _ move _ ih =>
    apply ih
    have eq := (segment move rfl start).2
    split at eq
    · assumption
    rw [move] at eq
    contradiction

private theorem returns (path : Again.Returns p b q ops u) (depth : big.depth = b.depth)
    (fits : u.ctrl.ticks ≤ big.steps) : Again.Returns p big q ops u := by
  induction path with
  | atEnd hit => exact .atEnd hit
  | step before move tail ih =>
    have mid := Nat.le_trans (ordered tail) fits
    have first := Nat.le_trans (ordered (.step before move tail)) fits
    exact .step before ((segment move depth first).2.trans (if_pos mid)) (ih fits)

theorem copyAt (ran : Again.nextCopy p b q = some u) (depth : big.depth = b.depth)
    (start : q.ctrl.ticks ≤ b.steps) (began : q.ctrl.ticks ≤ big.steps) :
    Again.nextCopy p big q = if u.ctrl.ticks ≤ big.steps then some u else none := by
  obtain ⟨ops,ne,path⟩ := Again.nextIff.mp ran
  split
  next fits => exact Again.nextIff.mpr ⟨ops,ne,returns path depth fits⟩
  next late =>
    cases hit : Again.nextCopy p big q with
    | none => rfl
    | some t =>
      obtain ⟨xs,more,other⟩ := Again.nextIff.mp hit
      have fit := ends other began
      have short : big.steps < b.steps := by
        have within := ends path start;omega
      have same := Again.nextIff.mpr ⟨xs,more,returns other depth.symm
        (Nat.le_trans fit (Nat.le_of_lt short))⟩
      rw [ran] at same
      cases same
      contradiction

#print axioms segment
#print axioms copyAt
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
