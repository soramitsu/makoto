import TaskInterleaving

/-!
A blocked join has a live target. Two different blocked callers cannot
target the same worker and no caller can join entry. In a finite pool
this leaves at least one live task that is not blocked on a join. This
argument does not require join targets to be newer than their callers.
-/

namespace Makoto.S1.Tasks.Rights

private theorem count (rel : Nat → Nat → Prop) (xs ys : List Nat)
    (nodup : xs.Nodup) (every : ∀ i ∈ xs, ∃ j ∈ ys, rel i j)
    (unique : ∀ i k j, rel i j → rel k j → i = k) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    obtain ⟨j,mem,target⟩ := every i (by simp)
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nodup
    have smaller : xs.length ≤ (ys.erase j).length := by
      apply ih _ rest
      intro k member
      obtain ⟨l,inside,h⟩ := every k (List.mem_cons_of_mem _ member)
      have diff : l ≠ j := by
        intro eq
        subst l
        exact fresh ((unique k i j h target) ▸ member)
      exact ⟨l,(List.mem_erase_of_ne diff).mpr inside,h⟩
    rw [List.length_erase_of_mem mem] at smaller
    have pos := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

theorem escape (rel : Nat → Nat → Prop) (xs : List Nat)
    (nodup : xs.Nodup) (main : mainId ∈ xs)
    (noMain : ∀ i, ¬rel i mainId)
    (unique : ∀ i k j, rel i j → rel k j → i = k) :
    ∃ i ∈ xs, ¬∃ j ∈ xs, rel i j := by
  apply Classical.byContradiction
  intro no
  have lower : xs.length ≤ (xs.erase mainId).length := by
    apply count rel _ _ nodup _ unique
    intro i live
    obtain ⟨j,member,edge⟩ := Classical.byContradiction (fun h => no ⟨i,live,h⟩)
    have diff : j ≠ mainId := fun eq => noMain i (eq ▸ edge)
    exact ⟨j,(List.mem_erase_of_ne diff).mpr member,edge⟩
  rw [List.length_erase_of_mem main] at lower
  have pos := List.length_pos_of_mem main
  omega

variable {Q V F : Type} {R : RightsOf Q} {r : Pool Q V} {entry : Q} {root : Tag}
  {s : Spec Q V} {m : Machine Q V F}

def Live (r : Pool Q V) (i : TaskId) := ∃ t q, r.tasks.read i = some (.live t q)

def Owns (R : RightsOf Q) (r : Pool Q V) (i j : TaskId) :=
  ∃ t, Holds R r i (.worker j t)

/-- A live task with no right to any live worker always exists. -/
theorem Good.leaf (g : Good R r) (valid : r.Valid s root) (main : Live r mainId) :
    ∃ i, Live r i ∧ ∀ j, Live r j → ¬Owns R r i j := by
  classical
  let xs := (List.range r.tasks.next).filter fun i => decide (Live r i)
  have membership : ∀ i, i ∈ xs ↔ Live r i := by
    intro i
    simp only [xs,List.mem_filter,List.mem_range,decide_eq_true_eq]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨_,_,read⟩ := h
    exact (valid.tasks.2 _ _ read).1.2
  have nodup : xs.Nodup := List.Pairwise.filter _ List.nodup_range
  have no : ∀ i, ¬Owns R r i mainId := by
    rintro i ⟨_,held⟩
    exact (g.present _ _ held).1 rfl
  have unique : ∀ i k j, Owns R r i j → Owns R r k j → i = k := by
    rintro i k j ⟨_,left⟩ ⟨_,right⟩
    exact g.unique _ _ _ _ left right rfl trivial
  obtain ⟨i,inside,leaf⟩ := escape (Owns R r) xs nodup ((membership _).mpr main) no unique
  exact ⟨i,(membership _).mp inside,fun j h edge => leaf ⟨j,(membership _).mpr h,edge⟩⟩

def Replies : Action Q V F → Prop
  | .host reply _ => ∃ v, reply v
  | _ => True

def Responsive (m : Machine Q V F) (s : Spec Q V) :=
  ∀ tag q, s.frame tag q → Replies (m.dispatch q)

def Blocked (m : Machine Q V F) (r : Pool Q V) :=
  ∃ i t q reply k, r.tasks.read i = some (.live t q) ∧
    m.dispatch q = .host reply k ∧ ¬∃ v, reply v

variable [DecidableEq V]

theorem blocked_host (goals : AllGoals m s) (policy : Policy R m s)
    (init : s.frame root entry) (empty : Empty R entry)
    (run : Reachable m (initial root entry) (.running r))
    (stuck : ¬∃ out, Step m (.running r) out) :
    Blocked m r := by
  have g : Good R r := preserve goals policy init empty run
  have valid := sound goals init _ run
  obtain ⟨main,wait⟩ := stalled goals init run
    (fun _ _ _ active => typed goals policy init empty run active) stuck
  obtain ⟨i,⟨t,q,active⟩,leaf⟩ := g.leaf valid ⟨root,main⟩
  have waiting := wait i t q active
  have rule := policy _ _ (valid.tasks.2 _ _ active).2.2
  cases act : m.dispatch q <;> rw [act] at waiting
  case host => exact ⟨i,t,q,_,_,active,act,waiting⟩
  case join j tag k =>
    rw [act] at rule
    exact False.elim (leaf j ⟨tag,waiting⟩ ⟨tag,t,q,active,rule.1⟩)
  all_goals exact False.elim waiting

theorem progress (goals : AllGoals m s) (policy : Policy R m s)
    (responsive : Responsive m s) (init : s.frame root entry) (empty : Empty R entry)
    (run : Reachable m (initial root entry) (.running r)) :
    ∃ out, Step m (.running r) out := by
  apply Classical.byContradiction
  intro stuck
  obtain ⟨_,_,_,_,_,active,act,no⟩ := blocked_host goals policy init empty run stuck
  have reply := responsive _ _ ((sound goals init _ run).tasks.2 _ _ active).2.2
  rw [act] at reply
  exact no reply

/-- Includes the refinement on any entry exit. There is no fairness or
    termination assumption, and an infinite sequence of steps is possible. -/
def SafeProgress (R : RightsOf Q) (m : Machine Q V F) (s : Spec Q V) (root : Tag) :
    State Q V F → Prop
  | .fault _ => False
  | .exit v => s.result root v
  | .running pool => Good R pool ∧
      (∀ i t q, pool.tasks.read i = some (.live t q) → (m.dispatch q).Handles pool) ∧
      ∃ out, Step m (.running pool) out

theorem soundness (goals : AllGoals m s) (policy : Policy R m s)
    (responsive : Responsive m s) (init : s.frame root entry) (empty : Empty R entry)
    {out : State Q V F} (run : Reachable m (initial root entry) out) :
    SafeProgress R m s root out := by
  cases out with
  | running =>
    exact ⟨preserve goals policy init empty run,
      fun _ _ _ active => typed goals policy init empty run active,
      progress goals policy responsive init empty run⟩
  | _ => exact sound goals init _ run

end Makoto.S1.Tasks.Rights
