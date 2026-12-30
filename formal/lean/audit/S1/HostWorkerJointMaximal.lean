import HostWorkerJointUntil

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

/-! An exact check of all maximal finite waits, including the empty
    stuck path. Only the part preceding the first retry is checked.
    The worker charges also force a retry along any infinite path. -/

theorem parentStep (success : Delivered p b d m s ks t) : 1 ∈ ks.map slot := by
  obtain ⟨pre,i,rest,u,v,rfl,_,_,_,_,_,_,_,after⟩ := success
  obtain ⟨left,right,_,_,_,_,rfl,_⟩ := after
  simp [slot]

theorem waitPath (origin : Origins p b m) (law : ListenerRules p b m)
    (paid : Paid p b s.pool xs) (ok : untilParent p b d m n s = true) :
    ∃ plan t, Trace p b d m s plan t ∧ plan.length ≤ n ∧
      (plan.length = n ∨ 1 ∈ plan.map slot) := by
  induction n generalizing s xs with
  | zero => exact ⟨[],s,.done,Nat.le_refl 0,Or.inl rfl⟩
  | succ n ih =>
    rw [untilParent,Bool.and_eq_true,hasStep origin paid.rows,List.all_eq_true] at ok
    obtain ⟨free,more⟩ := ok
    unfold Stuck at free
    obtain ⟨c,h⟩ := Classical.not_forall.mp free
    obtain ⟨v,used⟩ := Option.ne_none_iff_exists'.mp h
    have ev := taken origin used
    by_cases parent : slot c = 1
    · exact ⟨[c],v,.move used ev .done,Nat.succ_le_succ (Nat.zero_le _),Or.inr (by simp [parent])⟩
    have child := more v ((otherSteps origin paid.rows).mpr ⟨c,parent,used⟩)
    obtain ⟨plan,t,path,len,last⟩ := ih (ev.paid law paid).1 child
    exact ⟨c::plan,t,.move used ev path,Nat.succ_le_succ len,
      last.imp (congrArg Nat.succ) (List.Mem.tail _)⟩

theorem finiteWait
    (hit : Signal.check bs a minimum slice b d ks = some (p,q,s))
    (wait : s.main.wait = .park none) (openAt : s.main.result = none) :
    let driver := activeAt p a minimum slice b
    untilParent p b d driver (allowance b s ks) s = true ↔
      ∀ plan t, Trace p b d driver s plan t → Stuck p b d driver t →
        Delivered p b d driver s plan t := by
  dsimp only
  rw [exactWait boundOrigin (Signal.rules hit) (Signal.limits hit).2]
  constructor
  · intro all plan t path last
    by_cases enough : allowance b s ks ≤ plan.length
    · exact within hit wait openAt path (Or.inl enough)
    have parent : 1 ∈ plan.map slot := by
      apply Classical.byContradiction; intro silent
      exact all plan t path (Nat.lt_of_not_ge enough) silent last
    exact delivered path wait openAt (Or.inr (Nat.ne_of_gt (List.count_pos_iff.mpr parent)))
  intro all plan t path _ silent last
  exact silent (parentStep (all plan t path last))

theorem retryExists
    (hit : Signal.check bs a minimum slice b d ks = some (p,q,s))
    (wait : s.main.wait = .park none) (openAt : s.main.result = none)
    (ok : untilParent p b d (activeAt p a minimum slice b) (allowance b s ks) s = true) :
    let driver := activeAt p a minimum slice b
    ∃ plan t, Trace p b d driver s plan t ∧ plan.length ≤ allowance b s ks ∧
      Delivered p b d driver s plan t := by
  obtain ⟨plan,t,path,len,last⟩ := waitPath boundOrigin (Signal.rules hit) (Signal.limits hit).2 ok
  refine ⟨plan,t,path,len,?_⟩
  rcases last with long|parent
  · exact within hit wait openAt path (Or.inl (Nat.le_of_eq long.symm))
  exact delivered path wait openAt (Or.inr (Nat.ne_of_gt (List.count_pos_iff.mpr parent)))

theorem blocked
    (hit : Signal.check bs a minimum slice b d ks = some (p,q,s))
    (wait : s.main.wait = .park none) (openAt : s.main.result = none) :
    let driver := activeAt p a minimum slice b
    untilParent p b d driver (allowance b s ks) s = false ↔
      ∃ plan t, Trace p b d driver s plan t ∧ plan.length < allowance b s ks ∧
        Stuck p b d driver t ∧ ¬ Delivered p b d driver s plan t := by
  dsimp only
  have eq := finiteWait hit wait openAt
  dsimp only at eq
  rw [← Bool.not_eq_true,eq]
  constructor
  · intro bad
    obtain ⟨plan,no⟩ := Classical.not_forall.mp bad
    obtain ⟨t,rest⟩ := Classical.not_forall.mp no
    obtain ⟨path,stalled⟩ := not_imp.mp rest
    obtain ⟨last,missing⟩ := not_imp.mp stalled
    exact ⟨plan,t,path,Nat.lt_of_not_ge (fun h =>
      missing (within hit wait openAt path (Or.inl h))),last,missing⟩
  rintro ⟨plan,t,path,_,last,missing⟩ all
  exact missing (all plan t path last)

#print axioms parentStep
#print axioms waitPath
#print axioms finiteWait
#print axioms retryExists
#print axioms blocked
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
