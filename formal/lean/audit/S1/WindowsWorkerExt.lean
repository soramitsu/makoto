import WindowsWorkerRegistry

/-! The newest live row is the greatest key in the list. Lookup equality
    therefore determines both the head and the ordered remainder, even
    if failed launches or collections left holes in the numbering. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows.Links
set_option autoImplicit false
variable {V : Type} {n i j : Nat} {r u : Row V} {xs ys : Rows V}

private theorem below (order : Ordered n xs) (hit : find i xs = some r) : i < n := by
  induction xs generalizing n with
  | nil => contradiction
  | cons pair xs ih =>
    obtain ⟨k,v⟩ := pair
    rw [find] at hit
    by_cases eq : i = k
    · exact eq.symm ▸ order.2.1
    rw [if_neg eq] at hit
    exact Nat.lt_trans (ih order.2.2 hit) order.2.1

private theorem greatest (order : Ordered j ys)
    (hit : find i ((j,u)::ys) = some r) : i ≤ j := by
  by_cases eq : i = j
  · exact Nat.le_of_eq eq
  rw [find,if_neg eq] at hit
  exact Nat.le_of_lt (below order hit)

private theorem missing (order : Ordered i xs) : find i xs = none := by
  cases hit : find i xs with
  | none => rfl
  | some _ => exact False.elim (Nat.lt_irrefl i (below order hit))

private theorem uniqueRows (left : Ordered n xs) (right : Ordered n ys)
    (same : ∀ k, find k xs = find k ys) : xs = ys := by
  induction xs generalizing n ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons pair ys =>
      obtain ⟨j,u⟩ := pair
      have bad := same j
      rw [find,find,if_pos rfl] at bad
      contradiction
  | cons pair xs ih =>
    obtain ⟨i,r⟩ := pair
    have atLeft := same i
    rw [find,if_pos rfl] at atLeft
    cases ys with
    | nil => contradiction
    | cons pair ys =>
      obtain ⟨j,u⟩ := pair
      have atRight := (same j).symm
      rw [find,if_pos rfl] at atRight
      have eq := Nat.le_antisymm (greatest right.2.2 atLeft.symm) (greatest left.2.2 atRight.symm)
      subst j
      rw [find,if_pos rfl] at atLeft
      cases Option.some.inj atLeft
      refine congrArg (List.cons (i,r)) (ih left.2.2 right.2.2 ?_)
      intro k
      by_cases hit : k = i
      · subst k
        exact (missing left.2.2).trans (missing right.2.2).symm
      have tail := same k
      rw [find,if_neg hit,find,if_neg hit] at tail
      exact tail

theorem extensional {s t : State V} (hs : Valid s) (ht : Valid t) (same : view s = view t) :
    s = t := by
  obtain ⟨a,xs⟩ := s
  obtain ⟨b,ys⟩ := t
  have count : a + 1 = b + 1 := congrArg (fun q => q.next) same
  cases Nat.succ.inj count
  exact congrArg (State.mk a) (uniqueRows hs.2.2 ht.2.2 (fun k => congrArg (fun q => q.read k) same))

#print axioms extensional
end Makoto.S1.Cooperative.Lifecycle.Windows.Links
