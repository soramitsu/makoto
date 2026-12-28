import DataCertBounds
import DataCertSteps

/-! The accepted examples use canonical test receipts, with the actual
    checker from the direct S1 audit. The identity fields are fixture data.
    No release identity or output of a Rust verifier is assumed. -/
namespace Makoto.S1.Raw.Full.Goal.Cert.Bounds.Cases
open Schema NativeProof
set_option autoImplicit false
set_option maxRecDepth 65536
set_option linter.unusedSectionVars false

variable [Meaning]

def expected : EvidenceReplay.Expected :=
  ⟨"makoto-linear/4", List.replicate 32 0, "main::bounds", List.replicate 32 1⟩

def wire (weight : BitVec 64) : EvidenceReplay.Cert :=
  ⟨expected, .bounds, [], [], [], [[weight]], false⟩

def sample (weight : BitVec 64) : Certificate :=
  {depth := 8, kernelFuel := 16384, expected, bytes := EvidenceWire.render (wire weight)}

def x : Term := .var (.free 7 .MathInt)

def test (claim : Term) (hyps : List Term := []) : Obligation :=
  ⟨none, .assertion, [⟨7, .MathInt, .result⟩], hyps, claim⟩

def residue (high : Int) : Obligation :=
  let u := Term.bin .mod x (.int 8)
  test (.bin .and (.bin .le (.int 0) u) (.bin .lt u (.int high)))

def quotient (p : Term) : Obligation :=
  test (.bin .le (.int 0) (.bin .div x (.int 3))) [.prop true, p]

def nonneg : Term := .bin .le (.int 0) x

theorem reduced (w : BitVec 64) (established : Bool)
    (enc : EvidenceWire.canonical (wire w) = some (sample w).bytes) :
    EvidenceReplay.accept EvidenceRead.read EvidenceWire.canonical BoundsReceipt.route
      (MixedReceipt.invoke Steps.checker 16384) expected established (sample w).bytes =
      (if established && MixedReceipt.invoke Steps.checker 16384 [[-1]] [w] then some () else none) := by
  have read := EvidenceRoundtrip.read_canonical (wire w) _ (by rfl) (by rfl) enc
  have short : (sample w).bytes.length ≤ EvidenceSource.byteLimit := by
    simp only [EvidenceWire.canonical, bind, Option.bind_eq_some_iff] at enc
    obtain ⟨_,_,_,short,eq⟩ := enc
    rw [← Option.some.inj eq]
    by_cases h : (EvidenceWire.render (wire w)).length ≤ EvidenceSource.byteLimit
    · exact h
    · simp [guard, h] at short
  have fields : EvidenceSource.identityFields.all (EvidenceReplay.matchesField (wire w).toExpected expected) = true := by
    simp [EvidenceSource.identityFields, EvidenceReplay.matchesField, wire]
  unfold EvidenceReplay.accept
  simp only [read, enc, fields, bind, Option.bind_some, guard, short, if_true, pure, beq_self_eq_true]
  cases established <;>
    simp [wire, EvidenceReplay.regen, BoundsReceipt.route, EvidenceSource.kind, guard]
  rfl

def applicable (fact : Option Nat) (q : Question) : Bool :=
  match fact with
  | none => RawBounds.establish q.decls q.premises.length 7 q.claim
  | some i => RawBoundFacts.establish q.decls q.premises.length i 7 (slot q i) q.claim

def check (fact : Option Nat) (g : Obligation) : Bool :=
  match question id (fun _ => true) 8 g with
  | some q => applicable fact q
  | none => false

theorem reducedCover (w : BitVec 64) (fact : Option Nat) (g : Obligation)
    (enc : EvidenceWire.canonical (wire w) = some (sample w).bytes) :
    covers Steps.checker (.bounds (sample w) fact) g =
      (check fact g && MixedReceipt.invoke Steps.checker 16384 [[-1]] [w]) := by
  simp only [covers, check]
  change (match question id (fun _ => true) 8 g with
    | some q => decide (replay Steps.checker (sample w) fact q = some ())
    | none => false) = _
  cases h : question id (fun _ => true) 8 g with
  | none => rfl
  | some q =>
    have same : replay Steps.checker (sample w) fact q =
        EvidenceReplay.accept EvidenceRead.read EvidenceWire.canonical BoundsReceipt.route
          (MixedReceipt.invoke Steps.checker 16384) expected (applicable fact q) (sample w).bytes := by
      cases fact <;> rfl
    simp only [same, reduced w _ enc]
    cases (applicable fact q && MixedReceipt.invoke Steps.checker 16384 [[-1]] [w]) <;> rfl

theorem spelled : EvidenceWire.canonical (wire 1) = some (sample 1).bytes := by decide +kernel
theorem wrong : EvidenceWire.canonical (wire 0) = some (sample 0).bytes := by decide +kernel
theorem invoked : MixedReceipt.invoke Steps.checker 16384 [[-1]] [1] = true := by decide +kernel
theorem skipped : MixedReceipt.invoke Steps.checker 16384 [[-1]] [0] = false := by decide +kernel

theorem accepted :
    covers Steps.checker (.bounds (sample 1) none) (residue 8) = true ∧
    covers Steps.checker (.bounds (sample 1) (some 1)) (quotient nonneg) = true ∧
    covers Steps.checker (.bounds (sample 1) (some 1)) (quotient (.bin .ge x (.int 0))) = true := by
  simp only [reducedCover 1 _ _ spelled, invoked]
  decide +kernel

theorem valid (p : Program) :
    (residue 8).Valid p ∧ (quotient nonneg).Valid p :=
  ⟨certified Steps.checker accepted.1, certified Steps.checker accepted.2.1⟩

/-- The bounds certificate always presents the same constant matrix.
    It cannot settle a false claim or manufacture a missing premise. -/
theorem refused :
    covers Steps.checker (.bounds (sample 1) none) (residue 7) = false ∧
    covers Steps.checker (.bounds (sample 1) none) (quotient nonneg) = false ∧
    covers Steps.checker (.bounds (sample 1) (some 0)) (quotient nonneg) = false ∧
    covers Steps.checker (.bounds (sample 1) (some 2)) (quotient nonneg) = false ∧
    covers Steps.checker (.bounds (sample 1) (some 1)) (quotient (.bin .le x (.int 0))) = false ∧
    covers Steps.checker (.bounds (sample 0) none) (residue 8) = false := by
  simp only [reducedCover 1 _ _ spelled, reducedCover 0 _ _ wrong, invoked, skipped]
  decide +kernel

theorem shortDepth :
    covers Steps.checker (.bounds {sample 1 with depth := 1} none) (residue 8) = false := by
  decide +kernel

theorem malformed :
    covers Steps.checker (.bounds {sample 1 with bytes := []} none) (residue 8) = false := by
  decide +kernel

theorem missing :
    coversAll Steps.checker [.bounds (sample 1) none] [residue 8, quotient nonneg] = false := by
  simp [coversAll]

#print axioms accepted
#print axioms valid
#print axioms refused
#print axioms shortDepth
#print axioms malformed
#print axioms missing

end Makoto.S1.Raw.Full.Goal.Cert.Bounds.Cases
