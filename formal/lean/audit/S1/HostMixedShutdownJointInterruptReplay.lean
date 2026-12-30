import HostMixedShutdownJointInterruptWake

/-! Project a whole rolling-clock run onto actual task firings.
    The only possible stutter is a blocked parent. The worker meter
    charges the notifying worker, never the listener or a sibling. -/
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

theorem signalled (hit : Signal.notify p worker m j i = some u) :
    Tasks.Step (driver p level minimum slice worker m) (.running j.pool) (.running u.pool) := by
  have notice := Signal.signalled hit
  obtain ⟨_,_,_,_,live,_⟩ := notice.issued
  apply Tasks.Step.schedule live
  rw [(notifyAction hit live).1,notice.after]
  exact .finish notice.worker

theorem projected (origin : Signal.Origins p worker m)
    (law : Duration.ListenerRules p worker m) (paid : Signal.Paid p worker j.pool xs)
    (ready : Prepared p level minimum slice j)
    (hit : step p level minimum slice worker m j now k = some u) :
    (u.pool = j.pool ∧ u.main.wait = .park none ∧ ∃ tick, route j now k = .park tick) ∨
    Tasks.Step (driver p level minimum slice worker m) (.running j.pool) (.running u.pool) := by
  unfold step at hit
  cases choice : route j now k <;> rw [choice] at hit
  · exact .inr (ordinaryTurn origin law paid hit)
  · exact .inr (signalled hit)
  · rcases sleeping (worker := worker) (m := m) ready hit with ⟨same,wait⟩|fire
    · exact .inl ⟨same,wait,_,rfl⟩
    exact .inr fire
  exact .inr (awakened ready hit)

def Covered (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) :=
  ∀ ks u n, replay p level minimum slice worker m j ks = some (u,n) →
    Prepared p level minimum slice u

theorem prepend {a b : PoolState emptyObs} (fire : Tasks.Step m a b)
    (tail : Tasks.Reachable m b z) : Tasks.Reachable m a z := by
  induction tail with
  | refl => exact .step .refl fire
  | step _ go ih => exact .step ih go

theorem simulated (origin : Signal.Origins p worker m)
    (law : Duration.ListenerRules p worker m) (paid : Signal.Paid p worker j.pool xs)
    (checked : Covered p level minimum slice worker m j)
    (hit : replay p level minimum slice worker m j ks = some (u,n)) :
    Tasks.Reachable (driver p level minimum slice worker m) (.running j.pool) (.running u.pool) := by
  induction ks generalizing j n xs with
  | nil =>
    cases hit
    exact .refl
  | cons first more ih =>
    obtain ⟨now,k⟩ := first
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨v,go,_,count,rest,rfl,rfl⟩ := hit
    have once : replay p level minimum slice worker m j [(now,k)] =
        some (v,increments m j (route j now k)+0) := by
      simp only [replay,go,Option.bind_eq_bind,Option.bind_some]
      rfl
    have sub : Covered p level minimum slice worker m v :=
      fun _ _ _ tail => checked _ _ _ (replayJoined once tail)
    have next := ih ((moved go origin).paid law paid).1 sub rest
    rcases projected origin law paid (checked [] j 0 rfl) go with ⟨same,_⟩|fire
    · rw [← same]; exact next
    exact prepend fire next

#print axioms signalled
#print axioms projected
#print axioms prepend
#print axioms simulated
end Interrupt
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
