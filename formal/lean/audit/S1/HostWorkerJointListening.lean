import HostWorkerJointWait

/-! Recover every later park from the initial checked opening.
    The parent identifier and result field survive all joint choices.
    The scheduler need not have a finite execution tree. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Constructor.Entry.Dispatch.Rules.Levels.Rounds (Roster)
open Duration (ListenerRules)
open Listener
open Listener.Configured (activeAt)

variable {p : Schema.Program} {b d : Raw.Budget} {m : Mutex.Machine}
    {s t u : Joint} {i tag n k : Nat} {q w : Start} {ks : List Choice}
    {bs : List UInt8} {a : HostBox.Request emptyObs} {minimum slice : Nat}
    {xs : List Nat} {choice : Choice}

theorem fields (event : Event p b d m s choice t) :
    t.main.result = s.main.result ∧ t.main.id = s.main.id := by
  cases event with
  | select same _ _ _ => simp [same]
  | signal notice =>
    rw [notice.wake,Cooperative.unpark]
    split
    · exact ⟨rfl,rfl⟩
    split <;> exact ⟨rfl,rfl⟩
  | park _ slept => cases slept <;> exact ⟨rfl,rfl⟩
  | wake => exact ⟨rfl,rfl⟩

theorem identity (path : Trace p b d m s ks t) :
    t.main.result = s.main.result ∧ t.main.id = s.main.id := by
  induction path with
  | done => exact ⟨rfl,rfl⟩
  | move _ event _ ih =>
    obtain ⟨result,id⟩ := fields event
    exact ⟨ih.1.trans result,ih.2.trans id⟩

theorem recheck (hit : Signal.check bs a minimum slice b d [] = some (p,q,s))
    (path : Trace p b d (activeAt p a minimum slice b) (fresh q) ks t) :
    Signal.check bs a minimum slice b d ks = some (p,q,t) := by
  simp only [Signal.check,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit ⊢
  obtain ⟨_,_,r,init,_,_,rfl,rfl,rfl⟩ := hit
  refine ⟨_,_,r,init,t,?_,rfl,rfl,rfl⟩
  rw [Signal.start init]
  exact path.replay

theorem reached
    (hit : Signal.check bs a minimum slice b d [] = some (p,q,s))
    (path : Trace p b d (activeAt p a minimum slice b) (fresh q) ks t)
    (wait : t.main.wait = .park none)
    (progress : ∀ n, before p b d (activeAt p a minimum slice b) n s = true) :
    let driver := activeAt p a minimum slice b
    t.main.id = 1 ∧ t.main.result = none ∧
    (∃ plan v, Trace p b d driver t plan v ∧ plan.length ≤ allowance b t ks ∧
      Delivered p b d driver t plan v) ∧
    ∀ plan v, Trace p b d driver t plan v → plan.length = allowance b t ks ∨
      Stuck p b d driver v → Delivered p b d driver t plan v := by
  have later := recheck hit path
  obtain ⟨result,id⟩ := identity path
  refine ⟨id,result,boundedWait later wait result ?_⟩
  apply (exactPrefix boundOrigin (Signal.rules later) (Signal.limits later).2).mpr
  intro plan v run _
  have all := (unbounded boundOrigin (Signal.rules hit) (Signal.limits hit).2).mp progress
  have root := (fromCore hit).2.2.2
  cases root
  exact all _ _ (concatenate path run)

#print axioms fields
#print axioms identity
#print axioms recheck
#print axioms reached
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
