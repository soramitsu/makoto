import HostMixedShutdownJointInterruptOrdinary

/-! Blocked park leaves the source pool unchanged. A real return
    (early permit, cancellation, or wake) gives one host firing and
    the same checked continuation. No timeout is a possible answer. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Interrupt
open Offset.Alone (Safe)
variable {i tag : Nat} {yes : Bool} {v : Mutex.Start}
    {b : Raw.Budget} {s t : Mutex.Table} {z : PoolState emptyObs}

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {req service : HostBox.Request emptyObs} {bs observer bytes : List UInt8}
    {doc : Document} {packet : Packet} {ls : List Ukehi.Line} {profile : String}
    {rows : List (List UInt8)} {pick : Profiles.Policy} {extra : Nat} {prior : Drivers}

open Listener.Positive (codes)
open Listener.Configured (time)
variable {x : Raw.Full.Value} {w r : Mutex.Start} {k : Signal.Choice} {now : Nat}

def Prepared (p : Schema.Program) (level minimum slice : Nat) (j : Signal.Joint) :=
  ∀ v, j.pool.tasks.read 1 = some (.live 10 v) → Again.atPC v = 72 →
    Covers p (time level minimum slice v) v

theorem atReturn (live : j.pool.tasks.read 1 = some (.live 10 v))
    (ready : Prepared p level minimum slice j)
    (run : Listener.Positive.awake p (clock level minimum slice j) v x = some w) :
    Tasks.Step (driver p level minimum slice worker m)
      (.running j.pool) (.running (j.pool.resume 1 10 w)) := by
  rw [clock,live] at run
  change Listener.Positive.awake p (time level minimum slice v) v x = some w at run
  have park := requested run
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp park
  apply Tasks.Step.schedule live
  rw [show (driver p level minimum slice worker m).dispatch v =
      receive p (time level minimum slice v) v by simp [driver,action,park]]
  exact (fired (ready v live (selected hit).2.1)).mpr
    ⟨_,_,(Listener.Positive.retried run).code,run,rfl⟩

theorem immediate {saved : Listener.Positive.Meta}
    (hit : Listener.Positive.sleep p b v now j.main = some (saved,some w)) :
    ∃ x, Listener.Positive.awake p b v x = some w := by
  simp only [Listener.Positive.sleep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded] at hit
  obtain ⟨_,_,_,_,hit⟩ := hit
  cases hc : j.main.cancelled <;> cases hp : j.main.permit <;>
    simp [Cooperative.park,hc,hp,Option.bind_eq_some_iff] at hit <;> exact ⟨_,hit.1⟩

theorem sleeping (ready : Prepared p level minimum slice j)
    (hit : Signal.sleep p (clock level minimum slice j) j now = some u) :
    (u.pool = j.pool ∧ u.main.wait = .park none) ∨
    Tasks.Step (driver p level minimum slice worker m) (.running j.pool) (.running u.pool) := by
  unfold Signal.sleep at hit
  split at hit <;> try contradiction
  rename_i q live
  obtain ⟨⟨saved,op⟩,run,out⟩ := Option.bind_eq_some_iff.mp hit
  cases op with
  | none =>
    obtain ⟨_,_,_,_,rfl⟩ := Listener.Positive.asleep run
    cases out
    exact .inl ⟨rfl,rfl⟩
  | some w =>
    obtain ⟨x,awake⟩ := immediate run
    cases out
    exact .inr (atReturn live ready awake)

theorem awakened (ready : Prepared p level minimum slice j)
    (hit : Signal.resume p (clock level minimum slice j) j = some u) :
    Tasks.Step (driver p level minimum slice worker m) (.running j.pool) (.running u.pool) := by
  unfold Signal.resume at hit
  split at hit <;> try contradiction
  rename_i q live
  obtain ⟨⟨saved,w⟩,run,out⟩ := Option.bind_eq_some_iff.mp hit
  cases out
  simp only [Listener.Positive.wake,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at run
  obtain ⟨_,_,_,_,_,go,rfl,rfl⟩ := run
  exact atReturn live ready go

#print axioms atReturn
#print axioms immediate
#print axioms sleeping
#print axioms awakened
end Interrupt
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
