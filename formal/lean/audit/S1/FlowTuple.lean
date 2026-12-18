import FlowTerms

/-! Ukehi rules 2, §2.7. The witness for descent is one position
preceded by equal components. Only the old value at that position
has to be nonnegative. Later components may reset without a bound. -/
namespace Makoto.S1.Bridge

-- The scalar embedding distinguishes a final negative value from zero.
theorem descent_iff (a b : Int) :
    (a + 1).toNat < (b + 1).toNat ↔ 0 ≤ b ∧ a < b := by omega

namespace Tuple

def Less : List Int → List Int → Prop
  | x :: xs, y :: ys => (0 ≤ y ∧ x < y) ∨ (x = y ∧ Less xs ys)
  | _,_ => False

-- Fix the shape before induction. Unrestricted lexicographic order on
-- lists of different lengths would allow arbitrarily long suffixes.
theorem wellFounded {S A : Type} (value : S → A → Int) (rank : List A) :
    WellFounded (fun t s => Less (rank.map (value t)) (rank.map (value s))) := by
  induction rank with
  | nil =>
    constructor
    intro x
    exact .intro x fun _ h => False.elim h
  | cons a tail wf =>
    constructor
    intro s
    generalize eq : (value s a + 1).toNat = k
    induction k using Nat.strongRecOn generalizing s with
    | ind k smaller =>
      induction s using wf.induction with
      | h s tie =>
        constructor
        intro t lt
        change Less (value t a :: _) (value s a :: _) at lt
        rw [Less] at lt
        rcases lt with strict | ⟨same,rest⟩
        · exact smaller _ (eq ▸ (descent_iff _ _).mpr strict) t rfl
        · exact tie t rest (by rw [same,eq])

-- Keep the statement shape of symex::descent_claim. Each disjunct
-- repeats all earlier equalities, with both connectives grouped right.
private def build : List Term → List Term → List Term → Term
  | x :: xs, y :: ys, guards =>
    let strict := Term.and (.le (.int 0) y) (.lt x y)
    let first := guards.foldr Term.and strict
    if xs.isEmpty then first else .or first (build xs ys (guards ++ [.eq x y]))
  | _,_,_ => .truth false

def descent (now old : List Term) :=
  if now.length = old.length then build now old [] else Term.truth false

private theorem chain (gs : List Term) (p : Term) (ρ : Env) :
    (gs.foldr Term.and p).holds ρ ↔ Holds gs ρ ∧ p.holds ρ := by
  induction gs with
  | nil => simp [Holds]
  | cons g gs ih =>
    unfold Term.holds at *
    simp [Term.val,ih,Holds,Term.holds,and_assoc]

private theorem formula (now old gs : List Term) (ρ : Env) :
    (build now old gs).holds ρ ↔
      Holds gs ρ ∧ Less (now.map (Term.val ρ)) (old.map (Term.val ρ)) := by
  induction now generalizing old gs with
  | nil => simp [build,Term.holds,Term.val,Less]
  | cons x xs ih =>
    cases old with
    | nil => simp [build,Term.holds,Term.val,Less]
    | cons y ys =>
      have both (p q : Term) :
          (Term.or p q).holds ρ ↔ p.holds ρ ∨ q.holds ρ := by
        simp [Term.holds,Term.val]
        grind
      have extra : Holds (gs ++ [.eq x y]) ρ ↔ Holds gs ρ ∧ x.val ρ = y.val ρ := by
        simp [Holds,Term.holds,Term.val,or_imp,forall_and]
      have test : (Term.and (.le (.int 0) y) (.lt x y)).holds ρ ↔
          0 ≤ y.val ρ ∧ x.val ρ < y.val ρ := by simp [Term.holds,Term.val]
      rw [build]
      simp only [List.map_cons,Less]
      split
      · rename_i h
        have e : xs = [] := List.isEmpty_iff.mp h
        simp [e,chain,test,Less]
      · rw [both,chain,test,ih,extra]
        exact ⟨fun h => h.elim (fun a => ⟨a.1,.inl a.2⟩)
          (fun b => ⟨b.1.1,.inr ⟨b.1.2,b.2⟩⟩),
          fun h => h.2.elim (fun a => .inl ⟨h.1,a⟩)
            (fun b => .inr ⟨⟨h.1,b.1⟩,b.2⟩)⟩

theorem descent_spec (now old : List Term) (ρ : Env) :
    (descent now old).holds ρ ↔ now.length = old.length ∧
      Less (now.map (Term.val ρ)) (old.map (Term.val ρ)) := by
  unfold descent
  split
  · rename_i eq
    simp [formula,eq,Holds]
  · rename_i ne
    simp [Term.holds,Term.val,ne]

theorem malformed (x y : Term) (ρ : Env) :
    ¬ (descent [] []).holds ρ ∧ ¬ (descent [x] [y,x]).holds ρ ∧
    ¬ (descent [x,x] [y]).holds ρ := by
  simp [descent_spec,Less]

theorem reset :
    (descent [.int 0,.int 100] [.int 1,.int 0]).holds (fun _ => 0) ∧
    (descent [.int (-1),.int 5,.int (-1)] [.int (-1),.int 5,.int 0]).holds (fun _ => 0) ∧
    ¬ (descent [.int 1,.int 0] [.int 0,.int 9]).holds (fun _ => 0) ∧
    ¬ (descent [.int (-1),.int (-2)] [.int (-1),.int (-1)]).holds (fun _ => 0) ∧
    ¬ (descent [.int 3,.int 1] [.int 3,.int 1]).holds (fun _ => 0) := by
  unfold Term.holds
  decide +kernel

end Tuple
end Makoto.S1.Bridge
