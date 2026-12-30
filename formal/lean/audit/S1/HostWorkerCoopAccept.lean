import HostWorkerCoopCoverage

/-! The old and new trees use identical Core bytes, prefix choices,
    caller, host tape, allocation replies and depths. No failed
    schedule supplies a state for the final replay. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster)
open Duration (ListenerRules)
open Listener
open Listener.Configured (activeAt)
open Refill (atStep Extension)
open Refill.Automatic (largest prices)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b d high big : Raw.Budget} {m : Mutex.Machine}
    {s t u : Joint} {i tag n k fee : Nat} {q w : Start} {ks : List Choice}
    {bs : List UInt8} {a : HostBox.Request emptyObs} {minimum slice : Nat}

variable {cap listener : Nat}

structure Rechecked (bs : List UInt8) (a : HostBox.Request emptyObs)
    (minimum slice : Nat) (b d : Raw.Budget) (ks : List Choice)
    (n cap listener : Nat) (p : Schema.Program) (q : Start)
    (big : Raw.Budget) (t : Joint) : Prop where
  depth : Extension b big
  clock : Extension d (atStep d listener)
  ceiling : big.steps ≤ cap
  original : let model := activeAt p a minimum slice b
    let high := atStep d listener
    ∃ s fee, Trace p b d model (fresh q) ks s ∧ fee ≤ big.steps+1 ∧
      Accounted p b d high model s n fee ∧
      ∃ plan v, Trace p b d model s plan v ∧ Trigger p b d high model v fee
  entry : Signal.check bs a minimum slice big (atStep d listener) ks = some (p,q,t)
  closed : Tree.finish p big (atStep d listener) (activeAt p a minimum slice big) n t = true

theorem rechecked (ok : search bs a minimum slice b d ks n cap listener = some (p,q,big,t)) :
    Rechecked bs a minimum slice b d ks n cap listener p q big t := by
  simp only [search,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists] at ok
  obtain ⟨_,le,old,w,s,hit,fee,ask,_,positive,found⟩ := ok
  obtain ⟨size,seen,pass⟩ := List.exists_of_findSome?_eq_some found
  simp only [trial,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at pass
  obtain ⟨_,_,_,entry,_,finished,rfl,rfl,rfl,rfl⟩ := pass
  obtain ⟨oldDec,_,oldStart,_⟩ := fromCore hit
  obtain ⟨dec,_,start,_⟩ := fromCore entry
  cases Option.some.inj (oldDec.symm.trans dec)
  cases oldStart.symm.trans start
  obtain ⟨lo,hi⟩ := Refill.Automatic.limits seen
  obtain ⟨trace,all,cut⟩ := original hit ask positive
  exact ⟨⟨by change b.steps ≤ size;omega,rfl⟩,⟨le,rfl⟩,hi,
    ⟨s,fee,trace,by change fee ≤ size+1;omega,all,cut⟩,entry,finished⟩

#print axioms rechecked
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
