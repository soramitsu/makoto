import Init

/-! The ordered-set interface used by the validator's call graph.
    Inserting an index retains one copy. Iteration yields increasing
    indices. The pending vector is consumed from the other end. -/
namespace Makoto.S1.ValidatorBridge.Visitor
set_option autoImplicit false

def put (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j::js => if i < j then i::j::js else if i = j then j::js else j::put i js

def collect (seen events : List Nat) := events.foldl (fun xs i => put i xs) seen

theorem member (k i : Nat) (xs : List Nat) : k ∈ put i xs ↔ k = i ∨ k ∈ xs := by
  induction xs with
  | nil => simp [put]
  | cons j js ih =>
    rw [put]
    split
    · simp
    · split
      · subst i; simp
      · simp [ih,or_left_comm]

private theorem ordered {xs : List Nat} (ok : xs.Pairwise (· < ·)) (i : Nat) :
    (put i xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [put]
  | cons j js ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp ok
    rw [put]
    split
    · rename_i small
      refine List.pairwise_cons.mpr ⟨?_,ok⟩
      intro k inside
      rcases List.mem_cons.mp inside with rfl|more
      · exact small
      · exact Nat.lt_trans small (before k more)
    · split
      · exact ok
      · refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
        intro k inside
        rcases (member k i js).mp inside with rfl|more
        · omega
        · exact before k more

theorem keys (seen events : List Nat) (sorted : seen.Pairwise (· < ·)) :
    (collect seen events).Pairwise (· < ·) ∧
    ∀ k, k ∈ collect seen events ↔ k ∈ seen ∨ k ∈ events := by
  induction events generalizing seen with
  | nil => simp [collect,sorted]
  | cons i rest ih =>
    obtain ⟨asc,all⟩ := ih (put i seen) (ordered sorted i)
    refine ⟨asc,fun k => ?_⟩
    change k ∈ collect (put i seen) rest ↔ _
    rw [all,member,List.mem_cons]
    simp [or_assoc,or_left_comm]

private theorem distinct (xs : List Nat) : xs.eraseDups.Nodup := by
  have loop (todo found : List Nat) (ok : found.Nodup) :
      (List.eraseDupsBy.loop (· == ·) todo found).Nodup := by
    induction todo generalizing found with
    | nil => exact ok.perm (List.reverse_perm _).symm
    | cons i rest ih =>
      rw [List.eraseDupsBy.loop]
      split
      · exact ih found ok
      · rename_i miss
        apply ih
        refine List.nodup_cons.mpr ⟨?_,ok⟩
        intro hit
        have : found.any (fun x => i == x) = true :=
          List.any_eq_true.mpr ⟨i,hit,by simp⟩
        exact Bool.noConfusion (this.symm.trans miss)
  exact loop xs [] (by simp)

private theorem same {xs ys : List Nat} (left : xs.Pairwise (· > ·)) (right : ys.Pairwise (· > ·))
    (agree : ∀ k, k ∈ xs ↔ k ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have := agree y; simp at this
  | cons x xs ih =>
    cases ys with
    | nil => have := agree x; simp at this
    | cons y ys =>
      obtain ⟨lx,ls⟩ := List.pairwise_cons.mp left
      obtain ⟨ry,rs⟩ := List.pairwise_cons.mp right
      have xy : x = y := by
        have a := List.mem_cons.mp ((agree x).mp (by simp))
        have b := List.mem_cons.mp ((agree y).mpr (by simp))
        rcases a with rfl|a
        · rfl
        rcases b with rfl|b
        · rfl
        exact (Nat.lt_asymm (lx _ b) (ry _ a)).elim
      subst y
      refine congrArg (x :: ·) (ih ls rs ?_)
      intro k
      by_cases eq : k = x
      · subst k
        exact iff_of_false (fun h => Nat.lt_irrefl _ (lx x h)) (fun h => Nat.lt_irrefl _ (ry x h))
      simpa [eq] using agree k

/-- Exact equality of the pending vectors. This includes duplicate targets
    and the order in which the DFS processes the remaining ones. -/
theorem pop (events : List Nat) :
    (collect [] events).reverse = events.eraseDups.mergeSort fun a b => decide (b ≤ a) := by
  obtain ⟨lt,all⟩ := keys [] events (by simp)
  apply same (List.pairwise_reverse.mpr lt)
  · let le := fun a b : Nat => decide (b ≤ a)
    have ordered := List.pairwise_mergeSort (le := le)
      (by intro a b c; simp [le]; omega) (by intro a b; simp [le]; omega) events.eraseDups
    have unique : (events.eraseDups.mergeSort le).Pairwise (· ≠ ·) :=
      (distinct events).perm (List.mergeSort_perm _ _).symm
    exact (ordered.and unique).imp fun {_ _} h => by simp [le] at h; omega
  · intro k
    simp [all,List.mem_eraseDups]

#print axioms keys
#print axioms pop
end Makoto.S1.ValidatorBridge.Visitor
