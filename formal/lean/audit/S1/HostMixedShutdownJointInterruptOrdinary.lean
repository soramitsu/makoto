import HostMixedShutdownJointInterruptConstructor

/-! Ordinary selections retain the original observer, heap choices,
    lock oracle, atomic operation and wrap function. A fresh or active
    worker cannot be mistaken for the listener at its park site. -/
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

theorem actor (paid : Signal.Paid p worker j.pool xs)
    (law : Duration.ListenerRules p worker m)
    (live : j.pool.tasks.read i = some (.live tag v)) (other : i ≠ 1) :
    v.ctrl.live.fid ≠ 10 := by
  obtain ⟨pos,lt,_,workerTag⟩ := paid.rows.active live
  cases workerTag other
  rcases paid.issued i (by omega) lt with ⟨_,_,w,slot,fresh⟩|⟨_,_,active⟩
  · cases slot.symm.trans live
    rw [(fresh.initial law.entry).1]
    decide
  rw [(active v live).actor]
  decide

theorem ordinaryAction (paid : Signal.Paid p worker j.pool xs)
    (law : Duration.ListenerRules p worker m)
    (live : j.pool.tasks.read i = some (.live tag v)) (away : i = 1 → Again.atPC v ≠ 72)
    (ran : Tasks.Fire m j.pool i tag (m.dispatch v) (.running t)) :
    (driver p level minimum slice worker m).dispatch v = m.dispatch v := by
  have clear : Listener.Positive.park p (time level minimum slice v) v = none := by
    cases hit : Listener.Positive.park p (time level minimum slice v) v with
    | none => rfl
    | some c =>
      have h := selected hit
      by_cases main : i = 1
      · exact (away main h.2.1).elim
      exact (actor paid law live main h.1).elim
  simp only [driver,action,clear,Option.isSome_none,Bool.false_eq_true,if_false]
  rcases Signal.checked p worker m v with same|⟨bad,_⟩
  · exact same
  rw [bad] at ran
  cases ran

theorem ordinaryTurn (origin : Signal.Origins p worker m)
    (law : Duration.ListenerRules p worker m) (paid : Signal.Paid p worker j.pool xs)
    (hit : Signal.turn p worker m j i yes = some u) :
    Tasks.Step (driver p level minimum slice worker m) (.running j.pool) (.running u.pool) := by
  obtain ⟨_,_,_,live,away,fire⟩ := Signal.ordinary origin hit
  apply Tasks.Step.schedule live
  rw [ordinaryAction paid law live (fun e => (away e).2) fire]
  exact Growth.transfer (m := m) rfl fire

theorem notifyAction (hit : Signal.notify p worker m j i = some u)
    (live : j.pool.tasks.read i = some (.live tag v)) :
    (driver p level minimum slice worker m).dispatch v = .ret Raw.Full.unit ∧ tag = 14 := by
  obtain ⟨_,_,_,_,read,post,_⟩ := (Signal.signalled hit).issued
  cases Option.some.inj (read.symm.trans live)
  have clear : Listener.Positive.park p (time level minimum slice v) v = none := by
    cases check : Listener.Positive.park p (time level minimum slice v) v with
    | none => rfl
    | some c =>
      have bad := (selected check).1
      rw [post.worker] at bad
      contradiction
  simp only [Signal.notify,live,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    bne_iff_ne] at hit
  obtain ⟨_,_,hit⟩ := hit
  split at hit <;> try contradiction
  rename_i bad
  obtain ⟨⟨c,a,state⟩,sent,last⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨z,doneAt,_⟩ := Option.bind_eq_some_iff.mp last
  have full : Signal.finish p worker v = some z := by
    simp only [Signal.send,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at sent
    obtain ⟨_,_,_,_,run,rfl,rfl,_⟩ := sent
    exact Option.bind_eq_some_iff.mpr ⟨(_, _),run,doneAt⟩
  simp [driver,action,clear,Signal.action,bad,full]

#print axioms actor
#print axioms ordinaryAction
#print axioms ordinaryTurn
#print axioms notifyAction
end Interrupt
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
