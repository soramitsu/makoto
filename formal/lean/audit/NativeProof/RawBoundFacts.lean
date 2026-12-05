import audit.NativeProof.BoundsReceipt

namespace NativeProof.RawBoundFacts
open RawGround DirectFormula IntervalArithmetic RawBounds MixedDeclarations EvidenceReplay

private def lowerBound (id : Nat) : Nat → Interval :=
  fun j => if j = id then ⟨some 0, none⟩ else unknown

private theorem lower_contains (id : Nat) (v : Nat → Int) (h : 0 ≤ v id) :
    ∀ j, Contains (lowerBound id j) (v j) := by
  intro j
  by_cases eq : j = id
  · subst j
    simpa [lowerBound,Contains] using h
  · simpa [lowerBound,eq] using unknown_contains (v j)

/-- Only the original ordered variable and zero establish this interval.
The signed raw interpreter rejects a false hypothesis under the same assignment. -/
structure Fact (names : Names) (f : Nat) (p : Raw) where
  id : Nat
  sound : ∀ env v, Matches names env v → original (f+2) p env = some (.p true) → 0 ≤ v id

private theorem var_ge_zero (i : Nat) (env : Env) (v : Int) (read : env i = some (.z v)) (f : Nat) :
    original (f+2) (.infixOp .ge (.var i) (.int 0)) env = some (.p (decide (0 ≤ v))) := by
  simp [original,walk,read,fromOption,early,evaluator,combine,sourceInstruction,decode,carrier,kind]
  by_cases h : 0 ≤ v
  · simp [h,show ¬v<0 by omega]
  · simp [h,show v<0 by omega]

private theorem zero_le_var (i : Nat) (env : Env) (v : Int) (read : env i = some (.z v)) (f : Nat) :
    original (f+2) (.infixOp .le (.int 0) (.var i)) env = some (.p (decide (0 ≤ v))) := by
  simp [original,walk,read,fromOption,early,evaluator,combine,sourceInstruction,decode,carrier,kind]
  by_cases h : 0 ≤ v
  · simp [h,show ¬v<0 by omega]
  · simp [h,show v<0 by omega]

def parseFact (names : Names) (f : Nat) : (p : Raw) → Option (Fact names f p)
  | .infixOp .ge (.var i) (.int n) =>
    if h : n = 0 ∧ names i then some ⟨i,by
      intro env v bound premise
      rw [h.1,var_ge_zero i env (v i) (bound i h.2) f] at premise
      simpa using premise⟩ else none
  | .infixOp .le (.int n) (.var i) =>
    if h : n = 0 ∧ names i then some ⟨i,by
      intro env v bound premise
      rw [h.1,zero_le_var i env (v i) (bound i h.2) f] at premise
      simpa using premise⟩ else none
  | _ => none

def comparisonWith (names : Names) (fuel : Nat) (p : Raw) (fact : Fact names fuel p) :
    (t : Raw) → Option (PLift (∀ env v, Matches names env v →
      original (fuel+2) p env = some (.p true) → original (fuel+1) t env = some (.p true)))
  | .infixOp k a b => do
    let ⟨r,tag⟩ ← relation k
    let x ← parse names fuel a
    let y ← parse names fuel b
    let bounds := infer (lowerBound fact.id) (fun _ => unknown) fuel
    if yes : compareRanges (bounds x.scalar) (bounds y.scalar) r then
      return ⟨by
        intro env v bound premise
        have contained := fun e => infer_contains (lowerBound fact.id) (fun _ => unknown) v
          (lower_contains _ v (fact.sound env v bound premise)) (fun _ => unknown_contains _) fuel e
        exact tag ▸ RawBounds.comparison r x y env v bound
          (compare_sound r _ _ _ _ (contained x.scalar) (contained y.scalar) yes)⟩
    else none
  | _ => none

/-- This view reads the selected premise at its position in the complete
inventory. The other premises need no interpretation here. -/
def establish (ds : List Decl) (count index fuel : Nat) (slot : Option Raw) (claim : Raw) : Bool := Id.run do
  if index ≥ count then return false
  let some table := MixedDeclarations.initialize ds count | return false
  let some p := slot | return false
  let some f := parseFact (integers table) fuel p | return false
  return (comparisonWith (integers table) fuel p f claim).isSome

theorem established (ds : List Decl) (count index fuel : Nat) (slot : Option Raw) (claim : Raw)
    (accepted : establish ds count index fuel slot claim = true) (rho : Nat → BinderRead.Source α)
    (typed : Typed ds rho) (holds : ∀ p, slot = some p →
      original (fuel+2) p (MixedGoal.sourceEnv ds rho) = some (.p true)) :
    original (fuel+1) claim (MixedGoal.sourceEnv ds rho) = some (.p true) := by
  by_cases invalid : index ≥ count
  · simp [establish,invalid] at accepted
  · cases ready : MixedDeclarations.initialize ds count with
    | none => simp [establish,invalid,ready] at accepted
    | some table =>
      cases slot with
      | none => simp [establish,invalid,ready] at accepted
      | some p =>
        cases read : parseFact (integers table) fuel p with
        | none => simp [establish,invalid,ready,read] at accepted
        | some f =>
          have ok : (comparisonWith (integers table) fuel p f claim).isSome := by
            simpa [establish,invalid,ready,read] using accepted
          exact ((comparisonWith (integers table) fuel p f claim).get ok).down _ _
            (source_binding _ _ _ ready rho typed) (holds p rfl)

def replay (ds : List Decl) (count index : Nat) (slot : Option Raw) (claim : Raw) (fuel : Nat)
    (kernel : DirectAffineGoal.Kernel) (kf : Nat) (read : Bytes → Option Cert)
    (expected : Expected) (bytes : Bytes) :=
  accept read EvidenceWire.canonical BoundsReceipt.route (MixedReceipt.invoke kernel kf) expected
    (establish ds count index fuel slot claim) bytes

/-- An accepting canonical bounds certificate proves the original claim for
any original typed assignment on which the selected actual premise is true. -/
theorem checked_bytes (ds : List Decl) (count index : Nat) (slot : Option Raw) (claim : Raw) (fuel : Nat)
    (kernel : DirectAffineGoal.Kernel) (kf : Nat) (read : Bytes → Option Cert)
    (expected : Expected) (bytes : Bytes) (ok : replay ds count index slot claim fuel kernel kf read expected bytes = some ())
    (rho : Nat → BinderRead.Source α) (typed : Typed ds rho)
    (holds : ∀ p, slot = some p → original (fuel+2) p (MixedGoal.sourceEnv ds rho) = some (.p true)) :
    original (fuel+1) claim (MixedGoal.sourceEnv ds rho) = some (.p true) := by
  obtain ⟨c,ms,proof,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ ok
  exact established _ _ _ _ _ _ (BoundsReceipt.selected _ c ms proof.regenerated).2 rho typed holds

theorem original_premises (ds : List Decl) (premises : List Raw) (index : Nat) (claim : Raw) (fuel : Nat)
    (kernel : DirectAffineGoal.Kernel) (kf : Nat) (read : Bytes → Option Cert) (expected : Expected)
    (bytes : Bytes) (ok : replay ds premises.length index premises[index]? claim fuel kernel kf read expected bytes = some ())
    (rho : Nat → BinderRead.Source α) (typed : Typed ds rho)
    (holds : ∀ p ∈ premises, original (fuel+2) p (MixedGoal.sourceEnv ds rho) = some (.p true)) :
    original (fuel+1) claim (MixedGoal.sourceEnv ds rho) = some (.p true) :=
  checked_bytes _ _ _ _ _ _ _ _ _ _ _ ok rho typed fun p selected =>
    holds p (List.mem_of_getElem? selected)

end NativeProof.RawBoundFacts
