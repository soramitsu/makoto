import HostTypedHeightBoth

/-! A prefix cannot require more frames or steps than an extension.
    After any terminal answer other than the two resource limits,
    neither minimum changes and the entire state is fixed. -/
namespace Makoto.S1.Cooperative.Network.Typed.Charge.Height
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {c : Codes V} {s : System C V} {a : Answer V} {k n d : Nat}

variable [DecidableEq V] {fid : Nat} {seed : Seed} {xs ys : List (Answer V)}

def least (r : Nat × System C V) : Raw.Budget := ⟨r.2.pool.spent,r.1⟩

omit [DecidableEq V] in
theorem enough (r : Nat × System C V) : Room r (least r) :=
  ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem paid (cur : Raw.Cursor C) (p : Schema.Program) (c : Codes V)
    (fid : Nat) (seed : Seed) (xs : List (Answer V)) :
    let r := target cur p c fid seed xs
    run cur p (least r) c (initial cur p fid seed) xs = r.2 :=
  (joint _ _ _ _ _ _ _).2.mpr (enough _)

theorem before {b : Raw.Budget} (ok : Clear (run cur p b c s (xs ++ ys))) :
    Clear (run cur p b c s xs) := by
  let u := run cur p b c s xs
  by_cases active : u.pool.stop = .live
  · change Clear u
    simp [Clear,active]
  have eq : run cur p b c s (xs ++ ys) = u := by
    simp only [run,List.foldl_append]
    exact Network.stopped cur p b c u ys active
  rw [eq] at ok
  exact ok

theorem prefixRoom (cur : Raw.Cursor C) (p : Schema.Program) (c : Codes V)
    (fid : Nat) (seed : Seed) (xs ys : List (Answer V)) :
    Room (target cur p c fid seed xs) (least (target cur p c fid seed (xs ++ ys))) := by
  apply (joint _ _ _ _ _ _ _).1.mp
  apply before (ys := ys)
  rw [paid]
  exact clear _ _ _ _ _ _

theorem terminal (done : (target cur p c fid seed xs).2.pool.stop ≠ .live)
    (ys : List (Answer V)) :
    target cur p c fid seed (xs ++ ys) = target cur p c fid seed xs := by
  let r := target cur p c fid seed xs
  let next := target cur p c fid seed (xs ++ ys)
  have same : run cur p (least r) c (initial cur p fid seed) (xs ++ ys) = r.2 := by
    change run cur p (least r) c (initial cur p fid seed) (xs ++ ys) = r.2
    have cut : run cur p (least r) c (initial cur p fid seed) (xs ++ ys) =
        run cur p (least r) c (run cur p (least r) c (initial cur p fid seed) xs) ys := by
      simp only [run,List.foldl_append]
    rw [cut,paid]
    exact Network.stopped _ _ _ _ _ _ done
  have fit : Room next (least r) := (joint cur p (least r) c fid seed (xs ++ ys)).1.mp
    (by rw [same];exact clear _ _ _ _ _ _)
  have hit : next.2 = r.2 :=
    ((joint cur p (least r) c fid seed (xs ++ ys)).2.mpr fit).symm.trans same
  exact Prod.ext (Nat.le_antisymm fit.1 (prefixRoom cur p c fid seed xs ys).1) hit

#print axioms enough
#print axioms paid
#print axioms before
#print axioms prefixRoom
#print axioms terminal
end Makoto.S1.Cooperative.Network.Typed.Charge.Height
