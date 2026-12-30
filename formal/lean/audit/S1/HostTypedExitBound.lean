import HostTypedExitDelay

/-! The exact bound for an enabled exit is one greater than the
    longest possible delay. Only stability of the enabled return
    and exclusion of faults on this suffix are needed. -/
namespace Makoto.S1.Tasks.Shutdown
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {r u v : Pool Q V} {n k : Nat} {x : V} {f : F} {out : State Q V F}

def Stable (m : Machine Q V F) (r : Pool Q V) (x : V) :=
  ∀ a, Reachable m (.running r) (.running a) →
    Enabled m a x ∧ ∀ f, ¬Step m (.running a) (.fault f)

def Ends (m : Machine Q V F) (r : Pool Q V) (x : V) (n : Nat) :=
  Bound.finishes m (· = x) n (.running r)

theorem extend {s t : State Q V F} (go : Reachable m s t) (later : Reachable m t out) :
    Reachable m s out := by
  induction later with
  | refl => exact go
  | step _ one prior => exact .step prior one

theorem still (stable : Stable m r x) (go : Reachable m (.running r) (.running u)) :
    Stable m u x := fun a later => stable a (extend go later)

theorem exactBound (stable : Stable m r x) :
    Ends m r x n ↔ ¬∃ u, Delay m n r u := by
  induction n generalizing r with
  | zero =>
    exact ⟨fun h => False.elim h,fun bad => False.elim (bad ⟨r,.nil⟩)⟩
  | succ n ih =>
    obtain ⟨ok,safe⟩ := stable _ .refl
    rw [Ends,Bound.finishes]
    constructor
    · rintro ⟨_,bounded⟩ ⟨v,path⟩
      cases path with
      | cons one rest =>
        have first := stepOf one
        exact (ih (still stable (.step .refl first))).mp (bounded _ first) ⟨v,rest⟩
    intro absent
    refine ⟨⟨_,ok⟩,?_⟩
    intro state move
    cases state with
    | exit y => rw [Bound.finishes]; exact same move ok
    | fault f => exact False.elim (safe f move)
    | running a =>
      apply (ih (still stable (.step .refl move))).mpr
      rintro ⟨v,path⟩
      exact absent ⟨v,.cons (worker ok move) path⟩

theorem least (stable : Stable m r x) :
    (Ends m r x (n+1) ∧ ∀ k, Ends m r x k → n < k) ↔
      (∃ u, Delay m n r u) ∧ ¬∃ u, Delay m (n+1) r u := by
  rw [exactBound stable]
  constructor
  · rintro ⟨upper,lower⟩
    exact ⟨Classical.byContradiction (fun h => Nat.lt_irrefl n (lower n ((exactBound stable).mpr h))),upper⟩
  rintro ⟨⟨_,path⟩,bound⟩
  exact ⟨bound,fun _ ends => Nat.lt_of_not_ge fun le => (exactBound stable).mp ends (shorter path le)⟩

theorem terminal (stable : Stable m r x) (path : Delay m n r u) :
    Reachable m (.running r) (.exit x) ∧ Enabled m u x :=
  ⟨.step (reach path) (stable _ (reach path)).1,(stable _ (reach path)).1⟩

#print axioms extend
#print axioms still
#print axioms exactBound
#print axioms least
#print axioms terminal
end Makoto.S1.Tasks.Shutdown
