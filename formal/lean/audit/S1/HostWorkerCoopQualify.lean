import HostWorkerCoopFree

/-! One entry check for both cases. Return the original clocks
    without a retry when they suffice. Otherwise use the recorded
    charge to launch new trials under the same absolute ceilings. -/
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

abbrev Approval := Schema.Program × Start × Raw.Budget × Raw.Budget × Joint

def qualify (bs : List UInt8) (a : HostBox.Request emptyObs)
    (minimum slice : Nat) (b d : Raw.Budget) (ks : List Choice)
    (n cap listener : Nat) : Option Approval := do
  guard (b.steps ≤ cap && d.steps ≤ listener)
  let (p,q,s) ← Signal.check bs a minimum slice b d ks
  let high := atStep d listener
  let fee ← survey p b d high (activeAt p a minimum slice b) n s
  if fee == 0 then return (p,q,b,d,s)
  let (p,q,big,t) ← (prices (max b.steps (fee-1)) cap).findSome?
    (trial bs a minimum slice b high ks n)
  return (p,q,big,high,t)

theorem route
    (ok : qualify bs a minimum slice b d ks n cap listener = some (p,q,big,high,t)) :
    b.steps ≤ cap ∧ d.steps ≤ listener ∧
    ((big = b ∧ high = d ∧ Signal.check bs a minimum slice b d ks = some (p,q,t) ∧
        Tree.finish p b d (activeAt p a minimum slice b) n t = true) ∨
      (high = atStep d listener ∧
        search bs a minimum slice b d ks n cap listener = some (p,q,big,t))) := by
  simp only [qualify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists,
    Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,⟨capOK,le⟩,old,w,s,entry,fee,charged,rest⟩ := ok
  refine ⟨capOK,le,?_⟩
  split at rest
  · rename_i zero
    cases rest
    rw [beq_iff_eq.mp zero] at charged
    exact .inl ⟨rfl,rfl,entry,free.mp charged⟩
  rename_i pos
  have needed : 0 < fee := Nat.pos_of_ne_zero (by simpa using pos)
  simp only [Option.pure_def,Option.bind_some,Option.bind_eq_some_iff,Prod.exists,
    Option.some.injEq,Prod.mk.injEq] at rest
  obtain ⟨_,_,_,_,found,rfl,rfl,rfl,rfl,rfl⟩ := rest
  exact .inr ⟨rfl,by simp [search,le,entry,charged,needed,guard,found]⟩

theorem unchanged {cap listener : Nat}
    (fits : b.steps ≤ cap) (le : d.steps ≤ listener)
    (entry : Signal.check bs a minimum slice b d ks = some (p,q,t))
    (closed : Tree.finish p b d (activeAt p a minimum slice b) n t = true) :
    qualify bs a minimum slice b d ks n cap listener = some (p,q,b,d,t) := by
  have noCost := (free (high := atStep d listener)).mpr closed
  simp [qualify,fits,le,guard,entry,noCost]

#print axioms route
#print axioms unchanged
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Reserve
