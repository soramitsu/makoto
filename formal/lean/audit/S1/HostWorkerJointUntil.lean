import HostWorkerJointListening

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

/-! Check for a blocked schedule only until the first listener step.
    A worker alternative must keep its own slot when we remove
    duplicate grant choices. The check never descends past retry. -/

def others (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine) (s : Joint) :=
  ((candidates m s).filter (fun c => slot c != 1)).filterMap (step p b d m s)

theorem otherSteps (origin : Origins p b m) (rows : Roster s.pool) :
    t ∈ others p b d m s ↔ ∃ c, slot c ≠ 1 ∧ step p b d m s c = some t := by
  constructor
  · intro mem
    obtain ⟨c,h,ok⟩ := List.mem_filterMap.mp mem
    exact ⟨c,bne_iff_ne.mp (List.mem_filter.mp h).2,ok⟩
  rintro ⟨c,worker,ok⟩
  apply List.mem_filterMap.mpr
  cases c with
  | park | wake => exact (worker rfl).elim
  | signal i =>
    obtain ⟨q,_,_,_,live,_⟩ := (signalled ok).issued
    exact ⟨.signal i,List.mem_filter.mpr
      ⟨options rows live _ (by simp [controls,live]),bne_iff_ne.mpr worker⟩,ok⟩
  | select i yes =>
    obtain ⟨_,tag,w,live,_⟩ := ordinary origin ok
    obtain ⟨g,admit,hit⟩ := granted live ok
    exact ⟨.select i g,List.mem_filter.mpr
      ⟨options rows live _ (by simp [controls,live,admit]),bne_iff_ne.mpr worker⟩,hit⟩

theorem hasStep (origin : Origins p b m) (rows : Roster s.pool) :
    (!(moves p b d m s).isEmpty) = true ↔ ¬ Stuck p b d m s := by
  constructor
  · intro ok stop
    cases h : moves p b d m s with
    | nil => simp [h] at ok
    | cons t ts =>
      obtain ⟨c,hit,_⟩ := picked origin (show t ∈ moves p b d m s by simp [h])
      rw [stop] at hit
      contradiction
  intro free
  unfold Stuck at free
  obtain ⟨c,legal⟩ := Classical.not_forall.mp free
  obtain ⟨v,ok⟩ := Option.ne_none_iff_exists'.mp legal
  have mem := enumerated origin rows ok
  cases h : moves p b d m s with
  | nil => simp [h] at mem
  | cons => rfl

def untilParent (p : Schema.Program) (b d : Raw.Budget) (m : Mutex.Machine) :
    Nat → Joint → Bool
  | 0,_ => true
  | n+1,s => !(moves p b d m s).isEmpty && (others p b d m s).all (untilParent p b d m n)

theorem exactWait (origin : Origins p b m) (law : ListenerRules p b m)
    (paid : Paid p b s.pool xs) :
    untilParent p b d m n s = true ↔
      ∀ plan t, Trace p b d m s plan t → plan.length < n →
        1 ∉ plan.map slot → ¬ Stuck p b d m t := by
  induction n generalizing s xs with
  | zero => simp [untilParent]
  | succ n ih =>
    rw [untilParent,Bool.and_eq_true,hasStep origin paid.rows,List.all_eq_true]
    constructor
    · rintro ⟨here,children⟩ plan t path len silent
      cases path with
      | done => exact here
      | @move _ u _ c cs used ev tail =>
        have h : slot c ≠ 1 := fun e => silent (by simp [e])
        have child := children u ((otherSteps origin paid.rows).mpr ⟨c,h,used⟩)
        exact (ih (ev.paid law paid).1).mp child cs t tail (Nat.lt_of_succ_lt_succ len)
          (fun mem => silent (.tail _ mem))
    intro all
    refine ⟨all [] s .done (Nat.zero_lt_succ _) (by simp),?_⟩
    intro u mem
    obtain ⟨c,h,used⟩ := (otherSteps origin paid.rows).mp mem
    have ev := taken origin used
    apply (ih (ev.paid law paid).1).mpr
    intro cs v tail len silent
    exact all (c::cs) v (.move used ev tail) (Nat.succ_lt_succ len)
      (by simp [Ne.symm h,silent])

#print axioms otherSteps
#print axioms hasStep
#print axioms exactWait
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Signal.Tree.Finite
