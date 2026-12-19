import ProjectionGoals

/-! The emitted obligations are equivalent to concrete conditions on the
decoded stores, contracts and ranges. For necessity, construct environments
for the complete rows, including all element bounds and prior writes. -/
namespace Makoto.S1.Projection

set_option maxHeartbeats 1600000

theorem valid_cons {r : Row} {rs : List Row} :
    Valid (r :: rs) ↔ r.valid ∧ Valid rs := by simp [Valid]

theorem valid_nil : Valid [] := by simp [Valid]

theorem holds_cons {ρ : Env} {h : E .prop} {hs : List (E .prop)} :
    Holds ρ (h :: hs) ↔ h.eval ρ 0 ∧ Holds ρ hs := by simp [Holds]

theorem holds_nil (ρ : Env) : Holds ρ [] := by simp [Holds]

def Word (n : Nat) (x : Int) := 0 ≤ x ∧ x ≤ ↑(2^n-1 : Nat)

theorem word_iff (ρ : Env) (n : Nat) (x : E .int) :
    (word n x).eval ρ 0 ↔ Word n (x.eval ρ 0) := by
  simp [word,Word,E.eval]

theorem Fields.iff_safe {f : Fields} (bounded : f.Bounded) : Valid f.goals ↔ f.Safe := by
  simp only [goals,valid_cons,valid_nil,Row.valid,row,holds_cons,holds_nil,word_iff,
    E.eval,Bool.false_eq_true,↓reduceIte,and_true]
  constructor
  · rintro ⟨a,b,l,r⟩
    let put : Env := { ints := fun i => if i = 2 then f.x else if i = 3 then f.y else 0 }
    let fill : Env := { ints := fun i => if i = 1 then f.a else f.b
                        pairs := fun i => if i = 3 then (f.a,f.b) else (0,0) }
    unfold Bounded at bounded
    have pa := a put
    have pb := b put
    have pl := l fill
    have pr := r fill
    simp [Word,put,fill] at pa pb pl pr
    unfold Safe
    exact ⟨Int.ofNat_inj.mp (pa (by omega) (by omega)),Int.ofNat_inj.mp (pb (by omega) (by omega)),
      Int.ofNat_inj.mp (pl (by omega) (by omega)),Int.ofNat_inj.mp (pr (by omega) (by omega))⟩
  · rintro ⟨xa,yb,al,br⟩
    refine ⟨?_,?_,?_,?_⟩
    all_goals intro ρ h
    all_goals grind

end Makoto.S1.Projection
