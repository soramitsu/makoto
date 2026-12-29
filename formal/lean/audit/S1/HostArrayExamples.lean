import HostArrayLiteral

/-! Evaluate closed array example questions. Universals are accepted
    only when their guards prove the tested interval exhaustive. An
    unsupported subformula rejects the entire example, even under negation. -/
namespace Makoto.S1.Raw.Full.Goal.ArrayExamples
open Schema ExampleGoals
set_option autoImplicit false
set_option maxHeartbeats 2500000

abbrev Answer (env : Binding) (a : Term) := {v : Bool //
  ∀ [Meaning] (p : Schema.Program) (ρ : Valuation), Matches ρ env →
    (a.holds p ρ ↔ v = true)}

private def every (i : Nat) (a : Term) (one : ∀ j : Nat, Option (Answer (some (i,j)) a)) :
    (n : Nat) → Option {v : Bool // ∀ [Meaning] (p : Schema.Program) (ρ : Valuation),
      (∀ j : Nat, j < n → a.holds p (ρ.with (.bound i) (.int j))) ↔ v = true}
  | 0 => some ⟨true,by intro _ p ρ; simp⟩
  | n+1 => do
    let ⟨b,old⟩ ← every i a one n
    let ⟨c,last⟩ ← one n
    return ⟨b && c,by
      intro _ p ρ
      rw [Bool.and_eq_true,← old p ρ,← last p _ (bound ρ i n)]
      constructor
      · exact fun all => ⟨fun j h => all j (by omega),all n (by omega)⟩
      · intro h j hj
        by_cases e : j = n
        · subst j; exact h.2
        · exact h.1 j (by omega)⟩

private def universal (env : Binding) (i : Nat) (a : Term)
    (one : ∀ j : Nat, Option (Answer (some (i,j)) a)) : Option (Answer env (.all i .MathInt a)) := do
  let ⟨n,ok⟩ ← extent i a
  guard (n ≤ 64)
  let ⟨v,all⟩ ← every i a one n
  return ⟨v,by
    intro _ p ρ _
    rw [Term.holdsAll,← all p ρ]
    constructor
    · exact fun h j _ => h (.int j) .math
    · intro h d hd
      cases hd with
      | @math z =>
        apply ok p _ z (bound ρ i z)
        intro lo hi
        have hz : (z.toNat : Int) = z := by omega
        simpa only [hz] using h z.toNat (by omega)⟩

def evaluate : (fuel : Nat) → (env : Binding) → (a : Term) → Option (Answer env a)
  | 0,_,_ => none
  | n+1,env,.all i .MathInt a => universal env i a fun j => evaluate n (some (i,j)) a
  | n+1,env,.not a => do
    let ⟨b,ok⟩ ← evaluate n env a
    return ⟨!b,by intro _ p ρ h; simp [ok p ρ h]⟩
  | n+1,env,.bin .and a b => do
    let ⟨x,ax⟩ ← evaluate n env a
    let ⟨y,by'⟩ ← evaluate n env b
    return ⟨x && y,by intro _ p ρ h; simp [ax p ρ h,by' p ρ h]⟩
  | n+1,env,.bin .or a b => do
    let ⟨x,ax⟩ ← evaluate n env a
    let ⟨y,by'⟩ ← evaluate n env b
    return ⟨x || y,by intro _ p ρ h; simp [ax p ρ h,by' p ρ h]⟩
  | n+1,env,.bin .imp a b => do
    let ⟨x,ax⟩ ← evaluate n env a
    let ⟨y,by'⟩ ← evaluate n env b
    return ⟨!x || y,by intro _ p ρ h; rw [Term.holdsImp,ax p ρ h,by' p ρ h]; cases x <;> simp⟩
  | _+1,env,.bin .lt a b => do
    let ⟨x,ax⟩ ← integer env a
    let ⟨y,by'⟩ ← integer env b
    return ⟨decide (x < y),by
      intro _ p ρ h
      rw [Term.holdsLt,ax p ρ h,by' p ρ h,decide_eq_true_iff]
      rfl⟩
  | _+1,env,.bin .le a b => do
    let ⟨x,ax⟩ ← integer env a
    let ⟨y,by'⟩ ← integer env b
    return ⟨decide (x ≤ y),by
      intro _ p ρ h
      rw [Term.holdsLe,ax p ρ h,by' p ρ h,decide_eq_true_iff]
      rfl⟩
  | _+1,env,.bin .eq a b => do
    let ⟨x,ax⟩ ← integer env a
    let ⟨y,by'⟩ ← integer env b
    return ⟨decide (x = y),by intro _ p ρ h; simp [ax p ρ h,by' p ρ h,Image.int]⟩
  | _+1,_,_ => none

def check (p : Schema.Program) (e : Schema.Example) : Bool :=
  (questions p e).any fun qs => qs.all fun t => (evaluate 128 none t).any Subtype.val

def declarations (p : Schema.Program) : Bool :=
  p.specFns.isEmpty && p.lemmas.isEmpty && p.examples.all (check p)

theorem verified [Meaning] {p : Schema.Program} (ok : declarations p = true) :
    Scalar.Verified p := by
  intro e he
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 e he
  unfold check questions at h
  cases made : ExampleGoals.plan p e with
  | none => simp [made] at h
  | some q =>
    simp only [made,Option.map_some,Option.any_some] at h
    refine ⟨q,rfl,fun ρ => ?_⟩
    rw [← Scalar.sign made,← ExampleGoals.meaning]
    intro t mem
    have yes := List.all_eq_true.mp h t mem
    cases result : evaluate 128 none t with
    | none => simp [result] at yes
    | some v => exact (v.property p ρ (noBinding ρ)).mpr (by simpa [result] using yes)

end Makoto.S1.Raw.Full.Goal.ArrayExamples
