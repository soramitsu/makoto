import HostMixedSoloMoves

/-! Only a live task can fire. Check the exact atomic and removal
    rules and distinguish a deadlock from a terminal state. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC (actual)
variable {o : Heap.Oracle} {req : HostBox.Request obs} {q : Node obs}
    {f : Schema.Func} {c : Raw.Config Raw.Window} {t : Store}
variable {m : Driver obs} {r u : Pool obs} {v : Node obs} {z : PoolState obs}

theorem inner (s : Only r q) (j : Nat) (kind : Tasks.Kind) (t : Nat)
    (k : Raw.Full.Value → Node obs) :
    Enabled m r (.intoInner j kind t k) ↔ Acceptable m r (move m r (.intoInner j kind t k)) := by
  rw [move]
  cases read : Tasks.Selection.readCell r j kind t with
  | none =>
    refine iff_false_intro (stuck ?_)
    intro z fire
    cases fire with
    | intoInner hit =>
      rw [Tasks.Selection.readCell_iff.mpr hit] at read
      contradiction
  | some x =>
    have hit := Tasks.Selection.readCell_iff.mp read
    rw [Acceptable]
    refine Iff.trans ?_ (and_iff_right (s.resume _)).symm
    apply single (.intoInner hit)
    intro z fire
    cases fire with
    | intoInner seen =>
      rw [hit] at seen
      cases seen
      rfl

theorem atomic (s : Only r q) (j t : Nat) (op : Tasks.Atomic (Node obs) Raw.Full.Value) :
    Enabled m r (.atomic j t op) ↔ Acceptable m r (move m r (.atomic j t op)) := by
  rw [move]
  cases read : Tasks.Selection.readCell r j .atomic t with
  | none =>
    refine iff_false_intro (stuck ?_)
    intro z fire
    cases fire with
    | atomic hit =>
      rw [Tasks.Selection.readCell_iff.mpr hit] at read
      contradiction
  | some x =>
    have hit := Tasks.Selection.readCell_iff.mp read
    rw [Acceptable]
    refine Iff.trans ?_ (and_iff_right (s.resume _)).symm
    apply single (.atomic hit)
    intro z fire
    cases fire with
    | atomic seen =>
      rw [hit] at seen
      cases seen
      rfl

theorem accepted (s : Only r q) :
    Safe m (.running r) ↔ Acceptable m r (move m r (m.dispatch q)) := by
  rw [s.enabled]
  cases act : m.dispatch q with
  | next w =>
    rw [move,Acceptable,and_iff_right (s.resume w)]
    exact single .next (by intro _ h;cases h;rfl)
  | newCell c k =>
    rw [move,Acceptable]
    refine Iff.trans ?_ (and_iff_right (s.resume _)).symm
    exact single .newCell (by intro _ h;cases h;rfl)
  | ret x =>
    apply single (.exit rfl)
    intro _ h
    cases h with
    | exit => rfl
    | finish no => exact False.elim (no rfl)
  | fault e => exact single .fault (by intro _ h;cases h;rfl)
  | spawn => exact fork
  | atomic => exact atomic s _ _ _
  | intoInner => exact inner s _ _ _ _
  | join =>
    refine iff_false_intro (stuck ?_)
    intro _ h
    cases h with
    | join done => exact s.done done
  | host | withLock =>
    rw [move,Acceptable,← act]
    exact s.enabled.symm


#print axioms inner
#print axioms atomic
#print axioms accepted
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
