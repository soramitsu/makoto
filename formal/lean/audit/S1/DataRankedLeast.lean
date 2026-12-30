import DataRankedPositive

/-! Construct the least simultaneous truth assignment. The operator
    is monotone in the positive calls. At a fixed point, define each
    value by evaluating its actual body with that assignment. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Positive
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev Answers := Nat → List Image → Prop
def Below (x y : Answers) := ∀ i xs, x i xs → y i xs

def least (F : Answers → Answers) : Answers := fun i xs =>
  ∀ y, Below (F y) y → y i xs

theorem fixed (F : Answers → Answers) (monotone : ∀ x y, Below x y → Below (F x) (F y)) :
    F (least F) = least F := by
  have under : Below (F (least F)) (least F) := by
    intro i xs yes y closed
    have low : Below (least F) y := fun _ _ h => h _ closed
    exact closed i xs (monotone _ _ low i xs yes)
  funext i xs
  exact propext ⟨under i xs,fun h => h _ (monotone _ _ under)⟩

def prior (p : Program) (group later : Nat → Bool) (i : Nat) : Bool :=
  Residual.declared p i && !group i && !later i

def check (p : Program) (group later : Nat → Bool) : Bool :=
  p.specFns.zipIdx.all fun (f,i) => !group i ||
    (decide (f.ret = .Bool) && accepts (prior p group later) group f.body)

@[reducible] def input (group : Nat → Bool) (b : Meaning) (x : Answers) : Meaning :=
  ⟨@Meaning.value b,fun i => if group i then x i else @Meaning.truth b i⟩

noncomputable def value (p : Program) (group : Nat → Bool) (b : Meaning) (x : Answers)
    (i : Nat) (xs : List Image) : Image :=
  if group i then Helpers.eval p (input group b x) i xs else @Meaning.value b i xs

noncomputable def apply (p : Program) (group : Nat → Bool) (b : Meaning)
    (x : Answers) : Answers :=
  fun i xs => (value p group b x i xs).yes

variable {p : Program} {group later : Nat → Bool} {b : Meaning}

theorem row {i : Nat} {f : SpecFn} (ok : check p group later = true)
    (hit : p.specFns[i]? = some f) (take : group i = true) :
    accepts (prior p group later) group f.body = true := by
  have proof := List.all_eq_true.mp ok (f,i) (List.mem_zipIdx_iff_getElem?.mpr hit)
  simp [take] at proof
  exact proof.2

theorem monotone (ok : check p group later = true) (b : Meaning)
    (x y : Answers) (le : Below x y) : Below (apply p group b x) (apply p group b y) := by
  have same : Same (input group b x) (input group b y) (prior p group later) := by
    intro i h
    simp [prior] at h
    exact ⟨rfl,(if_neg (by simp [h.1.2])).trans (if_neg (by simp [h.1.2])).symm⟩
  have inc : Incl group (input group b x) (input group b y) := by
    intro i take xs
    change (if group i then x i else @Meaning.truth b i) xs →
      (if group i then y i else @Meaning.truth b i) xs
    rw [if_pos take,if_pos take]
    exact le i xs
  intro i xs
  unfold apply value
  cases take : group i with
  | false => simp
  | true =>
    cases hit : p.specFns[i]? with
    | none => simp [Helpers.eval,hit]
    | some f =>
      simp only [if_true,Helpers.eval,hit]
      exact mono same inc _ _ (row ok hit take)

theorem equation (ok : check p group later = true) (b : Meaning) :
    apply p group b (least (apply p group b)) = least (apply p group b) :=
  fixed _ (monotone ok b)

#print axioms fixed
#print axioms monotone
#print axioms equation
end Makoto.S1.Raw.Full.Goal.Ranked.Positive
