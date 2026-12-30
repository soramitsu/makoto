import HostTaskVariableCutoff

/-! Use the same shared-copy and task instructions at a
    different parent allowance. The worker budget is unchanged.
    No successful launch can cost less than five parent ticks. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
open Schema Raw.Full
open Mutex (Start generic)
open Mutex.Accept
open Constructor.Entry.Dispatch.Rules.Levels.Coverage (Clock.replayAt)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Relay.Entry.Suffix (seen asked)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Discovery

variable {p : Schema.Program} {f : Func} {b u : Raw.Budget}
    {q v w : Start} {xs : List Nat} {i n : Nat} {x : Int} {flag : Bool}

variable {ops : List EchoShared.Op} {worker : Raw.Budget}

theorem progress (hit : route p b q ops = some v) : q.ctrl.ticks ≤ v.ctrl.ticks := by
  have seen := (visited hit).1
  clear hit
  induction seen with
  | nil => exact Nat.le_refl _
  | cons _ _ _ _ _ _ ih => exact Nat.le_trans (Sequence.later {}) ih

theorem replay (hit : route p b q ops = some v)
    (depth : u.depth = b.depth) (paid : v.ctrl.ticks ≤ u.steps) :
    route p u q ops = some v := by
  have started := Nat.le_trans (progress hit) paid
  induction ops generalizing q with
  | nil => exact hit
  | cons op ops ih =>
    simp only [route,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit ⊢
    obtain ⟨ctrl,step,more⟩ := hit
    refine ⟨ctrl,?_,ih more (Nat.le_trans (progress more) paid)⟩
    obtain ⟨_,_,_,room,go,rfl⟩ := stepped step
    have time : spent Raw.machine u q.ctrl = false :=
      (Constructor.Entry.metered started (show (Raw.step Raw.machine p b {} q.ctrl).status ≠
        .switched by rw [go]; decide)).mpr (Nat.le_trans (progress more) paid)
    have same := Constructor.Entry.samePaid (p := p) room time depth {}
    simp only [CellStep.advance,time,same,room] at step ⊢
    exact step

theorem sendPaid (hit : send p b worker q = some (v,w))
    (depth : u.depth = b.depth) (paid : v.ctrl.ticks ≤ u.steps) :
    send p u worker q = some (v,w) := by
  simp only [send,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at hit ⊢
  obtain ⟨a,base,_,path,r,⟨pair,_⟩,src,slots,j,made,_,c,ran,rfl,rfl⟩ := hit
  exact ⟨a,base,_,replay path depth paid,r,⟨pair,paid⟩,src,slots,j,made,_,c,ran,rfl,rfl⟩

theorem sendCut (hit : send p b worker q = some (v,w)) (depth : u.depth = b.depth) :
    send p u worker q = if q.ctrl.ticks+5 ≤ u.steps then some (v,w) else none := by
  split
  next paid => exact sendPaid hit depth (by rw [(sent hit).elapsed]; exact paid)
  next short =>
    cases different : send p u worker q with
    | none => rfl
    | some pair =>
      obtain ⟨v',w'⟩ := pair
      have enough := (sent different).space
      rw [(sent different).elapsed] at enough
      contradiction

theorem sendFull (p : Schema.Program) (q : Start) (worker : Raw.Budget)
    (depth minimum slice : Nat) (wide : 5 ≤ slice) :
    send p (time depth minimum slice q) worker q =
      send p ⟨q.ctrl.ticks+5,depth⟩ worker q := by
  have paid : q.ctrl.ticks+5 ≤ (time depth minimum slice q).steps :=
    Nat.le_trans (Nat.add_le_add_left wide _) (Nat.le_max_right _ _)
  cases full : send p ⟨q.ctrl.ticks+5,depth⟩ worker q with
  | some pair =>
    obtain ⟨v,w⟩ := pair
    exact (sendCut full (u := time depth minimum slice q) rfl).trans (if_pos paid)
  | none =>
    cases actual : send p (time depth minimum slice q) worker q with
    | none => rfl
    | some pair =>
      obtain ⟨v,w⟩ := pair
      have seen := sendCut actual (u := ⟨q.ctrl.ticks+5,depth⟩) rfl
      rw [full,if_pos (Nat.le_refl _)] at seen
      contradiction

#print axioms progress
#print axioms replay
#print axioms sendPaid
#print axioms sendCut
#print axioms sendFull
end Discovery
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
