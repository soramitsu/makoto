import HostWorkerJointDelivered

/-! A finite bound on a no-deadline wait in a possibly infinite service.
    Every path of the indicated length includes a real notification and
    retry. Progress is required only up to that bound for existence. -/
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

theorem reach (origin : Origins p b m) (rule : ListenerRules p b m)
    (paid : Paid p b s.pool xs) (ok : before p b d m n s = true) :
    ∃ plan t, Trace p b d m s plan t ∧ plan.length ≤ n ∧
      (plan.length = n ∨ Cooperative.Active t.main) := by
  induction n generalizing s xs with
  | zero => exact ⟨[],s,.done,Nat.le_refl 0,Or.inl rfl⟩
  | succ n ih =>
    rw [before,Bool.and_eq_true,inspected origin paid.rows,List.all_eq_true] at ok
    rcases ok.1.2 with done | ⟨k,v,stepOk⟩
    · exact ⟨[],s,.done,Nat.zero_le _,Or.inr (returns done).1⟩
    have ev := taken origin stepOk
    obtain ⟨plan,t,path,len,last⟩ := ih (ev.paid rule paid).1
      (ok.2 v (enumerated origin paid.rows stepOk))
    exact ⟨k::plan,t,.move stepOk ev path,Nat.succ_le_succ len,last.imp_left (congrArg Nat.succ)⟩

def allowance (b : Raw.Budget) (s : Joint) (ks : List Choice) : Nat :=
  ((s.pool.tasks.next-2)*b.steps - (ks.length - (ks.map slot).count 1)) + 1

theorem within {plan : List Choice}
    (hit : Signal.check bs a minimum slice b d ks = some (p,q,s))
    (wait : s.main.wait = .park none) (openAt : s.main.result = none)
    (path : Trace p b d (activeAt p a minimum slice b) s plan t)
    (enough : allowance b s ks ≤ plan.length ∨ Cooperative.Active t.main) :
    Delivered p b d (activeAt p a minimum slice b) s plan t := by
  apply delivered path wait openAt
  rcases enough with long | done
  · right
    intro quiet
    have cap := interval hit path.replay quiet
    unfold allowance at long
    omega
  exact .inl done

theorem boundedWait
    (hit : Signal.check bs a minimum slice b d ks = some (p,q,s))
    (wait : s.main.wait = .park none) (openAt : s.main.result = none)
    (ok : before p b d (activeAt p a minimum slice b) (allowance b s ks) s = true) :
    let driver := activeAt p a minimum slice b
    (∃ plan t, Trace p b d driver s plan t ∧ plan.length ≤ allowance b s ks ∧
      Delivered p b d driver s plan t) ∧
    ∀ plan t, Trace p b d driver s plan t → plan.length = allowance b s ks ∨
      Stuck p b d driver t → Delivered p b d driver s plan t := by
  have paid := (Signal.limits hit).2
  have law := Signal.rules hit
  obtain ⟨plan,t,path,len,last⟩ := reach boundOrigin law paid ok
  refine ⟨⟨plan,t,path,len,within hit wait openAt path (last.imp_left (fun e => Nat.le_of_eq e.symm))⟩,?_⟩
  intro more v run endAt
  apply within hit wait openAt run
  by_cases enough : allowance b s ks ≤ more.length
  · exact Or.inl enough
  have ready := (exactPrefix boundOrigin law paid).mp ok more v run (Nat.lt_of_not_ge enough)
  rcases endAt with eq | stuck
  · exact Or.inl (Nat.le_of_eq eq.symm)
  exact Or.inr (maximal ready stuck).1

#print axioms reach
#print axioms within
#print axioms boundedWait
/-- Follow the actual choices of the given schedule, even if it never returns. -/
theorem prefixTrace (origin : Origins p b m)
    (states : Nat → Joint) (decisions : Nat → Choice)
    (steps : ∀ i, step p b d m (states i) (decisions i) = some (states (i+1))) :
    Trace p b d m (states 0) ((List.range n).map decisions) (states n) := by
  induction n with
  | zero => exact .done
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_singleton]
    exact concatenate ih (.move (steps n) (taken origin (steps n)) .done)

/-- No fairness premise is needed for a parked listener along an infinite
    continuation. The outstanding worker charges bound the first retry. -/
theorem infiniteDelivery
    (hit : Signal.check bs a minimum slice b d ks = some (p,q,s))
    (wait : s.main.wait = .park none) (openAt : s.main.result = none)
    (states : Nat → Joint) (decisions : Nat → Choice) (start : states 0 = s)
    (steps : ∀ i, step p b d (activeAt p a minimum slice b) (states i) (decisions i) =
      some (states (i+1))) :
    let cap := allowance b s ks
    Delivered p b d (activeAt p a minimum slice b) s ((List.range cap).map decisions)
      (states cap) := by
  have path := prefixTrace (n := allowance b s ks) boundOrigin states decisions steps
  rw [start] at path
  exact within hit wait openAt path (Or.inl (by simp))

#print axioms prefixTrace
#print axioms infiniteDelivery
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
