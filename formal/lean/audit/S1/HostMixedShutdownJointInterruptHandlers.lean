import HostMixedShutdownJointInterruptClosed

/-! Invert the original task rule at an ordinary turn, including
    nondeterministic grant, refusal and every allowed lock oracle.
    A checked zero return is terminal in the adjusted driver too. -/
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

variable {K : Signal.Joint → Prop}

theorem Closed.atOrdinary (h : Closed p level minimum slice worker m K) (good : K j)
    (origin : Signal.Origins p worker m) (law : Duration.ListenerRules p worker m)
    (live : j.pool.tasks.read i = some (.live tag v))
    (hit : Signal.turn p worker m j i yes = some u) :
    Handles K (driver p level minimum slice worker m) j.pool i tag v := by
  obtain ⟨_,_,_,slot,away,run⟩ := Signal.ordinary origin hit
  cases Option.some.inj (slot.symm.trans live)
  obtain ⟨_,paid⟩ := h.paid j good
  have free : Signal.available j i v = true := by
    simp only [Signal.turn,live,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at hit
    exact hit.choose_spec.1
  unfold Handles
  rw [ordinaryAction paid law live (fun e => (away e).2) run]
  refine ⟨⟨_,Growth.transfer (m := m) rfl run⟩,?_⟩
  intro z fire
  have original := Growth.transfer (m := driver p level minimum slice worker m) (k := m) rfl fire
  cases z with
  | fault => exact (Signal.Tree.exclusive origin run original).elim
  | exit =>
    generalize pool : u.pool = table at run
    generalize eq : m.dispatch v = act at original run
    cases original with
    | exit main =>
      cases run with
      | finish other => exact (other main).elim
  | running t =>
    obtain ⟨grant,found⟩ := Listener.Segments.recover origin original
    have turn : Signal.turn p worker m j i grant = some ⟨t,j.main⟩ := by
      simp [Signal.turn,live,free,found,guard]
    exact .inr ⟨_,h.turn j good i grant _ turn,rfl⟩

theorem atExit (live : j.pool.tasks.read 1 = some (.live tag v))
    (stop : Signal.zero p b m j = true) :
    (driver p level minimum slice worker m).dispatch v = .ret (number 0 .U8) := by
  obtain ⟨_,⟨q,_,_,slot,ended⟩,exit⟩ := Signal.returns stop
  cases Option.some.inj (slot.symm.trans live)
  obtain ⟨_,choice⟩ := ended.choice
  obtain ⟨_,_,_,_,stack,fetch⟩ := choice.site
  have pc : Again.atPC v = 71 := by
    simp only [Again.atPC,Raw.Full.place,stack,fetch]
    rfl
  have noneAt : Listener.Positive.park p (time level minimum slice v) v = none := by
    cases h : Listener.Positive.park p (time level minimum slice v) v with
    | none => rfl
    | some c => rw [(selected h).2.1] at pc; contradiction
  cases exit with
  | schedule main fire =>
    generalize act : m.dispatch _ = a at fire
    cases fire with
    | exit first =>
      subst_vars
      cases live.symm.trans main
      simp [driver,action,noneAt,act,Signal.action]

theorem handlesExit (live : j.pool.tasks.read 1 = some (.live tag v))
    (stop : Signal.zero p b m j = true) :
    Handles K (driver p level minimum slice worker m) j.pool 1 tag v := by
  unfold Handles
  rw [atExit live stop]
  refine ⟨⟨_,.exit rfl⟩,?_⟩
  intro z fire
  cases fire with
  | exit => exact .inl rfl
  | finish other => exact (other rfl).elim

#print axioms Closed.atOrdinary
#print axioms atExit
#print axioms handlesExit
end Interrupt
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
