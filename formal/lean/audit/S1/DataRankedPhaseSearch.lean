import DataRankedPhaseScan

/-! Synthesize phases from the parsed equations for a fixed choice
    of levels and measured parameters. A round freezes declarations
    whose permitted calls already pass, and advances the others. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.Phase
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Search

variable {p : Program} {u : Plan} {a b : Nat → Nat} {i n k : Nat}
    {s : Facts} {e : Spec}

def Keeps (p : Program) (a b : Nat → Nat) (i : Nat) : Prop :=
  ∀ j, min p.specFns.length (a j) < min p.specFns.length (a i) →
    min p.specFns.length (b j) < min p.specFns.length (b i)

theorem move (keep : Keeps p a b i)
    (ok : accepts p ⟨u,a⟩ i n s e = true) : accepts p ⟨u,b⟩ i n s e = true := by
  induction n generalizing e s with
  | zero => exact ok
  | succ n ih =>
    rw [accepts,Bool.or_eq_true] at ok ⊢
    rcases ok with strict | more
    · exact .inl strict
    right
    unfold descend at more ⊢
    split at more <;> try contradiction
    · simp only [forward,Bool.and_eq_true,decide_eq_true_eq] at more
      simp only [forward,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨more.1,⟨more.2.1.1,keep _ more.2.1.2⟩,more.2.2⟩
    all_goals
      try simp only [Bool.and_eq_true] at more ⊢
      first
      | exact ih more
      | exact ⟨ih more.1,ih more.2⟩
      | exact ⟨⟨ih more.1.1,ih more.1.2⟩,ih more.2⟩

def ready (p : Program) (u : Plan) (n : Nat) (a : Nat → Nat) (i : Nat) :=
  (p.specFns[i]?).all fun f => accepts p ⟨u,a⟩ i n (.start false) f.body

theorem transfer (keep : Keeps p a b i)
    (ok : ready p u n a i = true) : ready p u n b i = true := by
  unfold ready at ok ⊢
  cases h : p.specFns[i]? with
  | none => rfl
  | some f =>
    rw [h] at ok
    exact move (u := u) (e := f.body) (s := .start false) (n := n) keep ok

theorem all : check p ⟨u,a⟩ n = true ↔ ∀ i, ready p u n a i = true := by
  constructor
  · intro ok i
    unfold ready
    cases h : p.specFns[i]? with
    | none => rfl
    | some f => exact List.all_eq_true.mp ok (f,i) (List.mem_zipIdx_iff_getElem?.mpr h)
  intro ok
  apply List.all_eq_true.mpr
  rintro ⟨f,i⟩ mem
  have atSlot := ok i
  rw [ready,List.mem_zipIdx_iff_getElem?.mp mem] at atSlot
  exact atSlot

/-- Materialize each round once. A lookup outside the declaration
    table leaves the phase unchanged. -/
def rounds (p : Program) (u : Plan) (n : Nat) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | k+1 =>
    let a := rounds p u n k
    let slots := ((List.range p.specFns.length).map fun i =>
      if ready p u n a i then a i else k+1).toArray
    fun i => (slots[i]?).getD (a i)

theorem step : rounds p u n (k+1) i =
    if ready p u n (rounds p u n k) i then rounds p u n k i else k+1 := by
  rw [rounds]
  by_cases inside : i < p.specFns.length
  · simp [inside]
  · simp [inside,ready]

theorem bounded (p : Program) (u : Plan) (n k i : Nat) : rounds p u n k i ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [step]
    split <;> omega

#print axioms move
#print axioms transfer
#print axioms all
#print axioms step
#print axioms bounded
end Search
end Makoto.S1.Raw.Full.Goal.Ranked.Phase
