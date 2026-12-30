import HostMixedCapacityDispatch

/-! Reduce the first read to the actual retry or shared-copy
    continuation. Preserve the base driver's duty outside the
    reader, including the case when discovery returns no path. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

def following (p : Schema.Program) (level minimum slice : Nat) (m d : Mutex.Machine)
    (t : Mutex.Table) (a : Mutex.Start) : Prop :=
  let b := Listener.Configured.time level minimum slice a
  if a.ctrl.ticks < 38 then Enabled d t (m.dispatch a) else
    match Listener.Configured.receive p b a with
    | some (flag,v,x) =>
      Listener.Configured.Read p b a flag v x ∧ Offset.Alone.Safe d (.running (t.resume 1 10 v))
    | none => Enabled d t (m.dispatch a)

variable {d : Mutex.Machine}

theorem firstRead :
    Enabled d t (reading p level minimum slice m a) ↔
      following p level minimum slice m d t a := by
  unfold reading following
  dsimp only
  split
  · rfl
  cases hit : Listener.Configured.receive p (Listener.Configured.time level minimum slice a) a with
  | none => rfl
  | some triple =>
    obtain ⟨flag,v,x⟩ := triple
    dsimp only
    rw [and_iff_right (Listener.Configured.received hit)]
    exact Offset.Alone.single .next (by intro _ one; cases one; rfl)

def remaining (p : Schema.Program) (level minimum slice : Nat) (m d : Mutex.Machine)
    (t : Mutex.Table) (a u : Mutex.Start) (cap : Nat) : Prop :=
  if 38 ≤ a.ctrl.ticks ∧ cap ≠ 0 then
    a.ctrl.ticks + 7 ≤ Listener.allowance minimum slice a ∧
      following p level minimum slice m d (t.resume 1 10 u) u
  else following p level minimum slice m d t a

theorem Entry.turn (seen : Entry p level a u cap) (alone : Only t a) :
    let d := machine p b o (install p level minimum slice worker m)
    Offset.Alone.Safe d (.running t) ↔ remaining p level minimum slice m d t a u cap := by
  intro d
  refine (alone.enabled (m := d)).trans ?_
  unfold remaining d
  rw [seen.dispatch]
  split
  next setup =>
    split
    next paid =>
      rw [and_iff_right paid]
      refine (Offset.Alone.single .next (by intro _ one; cases one; rfl)).trans ?_
      refine (alone.resume u).enabled.trans ?_
      rw [readTurn seen.header seen.next]
      exact firstRead
    next short =>
      exact ⟨fun h => False.elim (faultUnsafe (h.2 _ .fault)),fun enough => False.elim (short enough.1)⟩
  next _ =>
    exact firstRead

#print axioms firstRead
#print axioms Entry.turn
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
