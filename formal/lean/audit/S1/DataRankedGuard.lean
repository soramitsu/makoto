import DataRankedCalls

/-! A comparison can establish positivity on either branch of a
    conditional. The fact can be used by any number of calls under
    that branch, including inside nested guards. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def threshold (yes : Bool) (n : Int) : SpecBinOp → Bool
  | .Le => !yes && decide (0 ≤ n)
  | .Lt => !yes && decide (0 < n)
  | .Gt => yes && decide (0 ≤ n)
  | .Ge => yes && decide (0 < n)
  | _ => false

def comparison (key : Nat) (yes : Bool) : Spec → Bool
  | ⟨.Binary op a ⟨.Int d,.MathInt,_⟩,.Bool,_⟩ =>
    quantity key a && d.toInt?.any fun n => threshold yes n op
  | _ => false

def nonempty (key : Nat) (yes : Bool) : Spec → Bool
  | ⟨.Binary op ⟨.SeqLen ⟨.Local x,_,_⟩,.MathInt,_⟩ ⟨.Int d,.MathInt,_⟩,.Bool,_⟩ =>
    x == key && decide (d.toInt? = some 0) &&
      match op with
      | .Eq => !yes
      | .Ne => yes
      | _ => false
  | _ => false

def guarded (key : Nat) (yes : Bool) (e : Spec) : Bool :=
  comparison key yes e || nonempty key yes e

variable {p : Program} {u : Plan} {M N : Meaning} {i j : Nat} {xs : List Image}
    {v : View} {armed yes : Bool} {e : Spec} {key : Nat}

theorem comparedPositive (ok : comparison key yes e = true)
    (test : (@mean M p v e).yes ↔ yes = true) : 0 < size (v.cur key) := by
  unfold comparison at ok
  split at ok <;> try contradiction
  rename_i op a d _ _
  obtain ⟨q,lit⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨n,val,cut⟩ := (Option.any_eq_true ..).mp lit
  have le := bound (p := p) (v := v) (M := M) q
  cases op <;> cases yes <;> simp [threshold] at cut
  all_goals
    simp [mean,meanBinary,intOp,compared,Image.numInt,judgedYes,val] at test
    omega

theorem lengthPositive (ok : nonempty key yes e = true)
    (test : (@mean M p v e).yes ↔ yes = true) : 0 < size (v.cur key) := by
  unfold nonempty at ok
  split at ok <;> try contradiction
  rename_i op x _ _ _ d _ _
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨rfl,zero⟩,cut⟩ := ok
  have le : (v.cur x).children.length ≤ size (v.cur x) := Nat.le_max_right _ _
  have math : isBool p .MathInt = false := rfl
  cases op <;> cases yes <;> simp at cut
  all_goals
    simp [mean,zero,meanBinary,math,judgedYes] at test
    exact Nat.lt_of_lt_of_le (List.length_pos_iff.mpr test) le

theorem positive (guardedPath : armed || guarded key yes e)
    (priorPos : armed → 0 < size (v.cur key))
    (test : (@mean M p v e).yes ↔ yes = true) :
    0 < size (v.cur key) := by
  rcases Bool.or_eq_true_iff.mp guardedPath with old | new
  · exact priorPos old
  exact (Bool.or_eq_true_iff.mp new).elim (fun h => comparedPositive h test)
    (fun h => lengthPositive h test)

#print axioms comparedPositive
#print axioms lengthPositive
#print axioms positive
end Makoto.S1.Raw.Full.Goal.Ranked
