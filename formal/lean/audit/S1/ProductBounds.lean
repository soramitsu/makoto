import DataCertBounds

/-!
Extend the S1 bounds replay to an ordered list of integer equalities and
non-strict inequalities. A premise can narrow a declared variable on either
side. Every update uses only a comparison that holds for the same assignment
as the claim. No intervals, matrices or assumed facts come from the receipt.
-/
namespace Makoto.S1.Raw.Full.Goal.Cert.Bounds.Product
open Schema NativeProof NativeProof.IntervalArithmetic
open NativeProof.RawGround (Raw)
open NativeProof.RawBounds (Names)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

def rangeOf (s : IntervalArithmetic.Store) (fuel : Nat) := infer s (fun _ => unknown) fuel

theorem rangeOf_valid {s : IntervalArithmetic.Store} {v : Nat → Int} (ok : Consistent v s) (fuel : Nat) (e : Scalar) :
    Contains (rangeOf s fuel e) (e.value v) :=
  infer_contains s (fun _ => unknown) v ok (fun _ => unknown_contains _) fuel e

def narrow (s : IntervalArithmetic.Store) (a : Scalar) (b : Interval) : IntervalArithmetic.Store :=
  match a with
  | .atom i => updateAt s i b
  | _ => s

theorem narrow_valid {s : IntervalArithmetic.Store} {v : Nat → Int} {a : Scalar} {b : Interval}
    (ok : Consistent v s) (contains : Contains b (a.value v)) : Consistent v (narrow s a b) := by
  cases a <;> first | exact ok | exact updateAt_valid _ _ _ _ ok contains

/-- Learn both directions from equality, or just the upper bound of the left
    side and the lower bound of the right side from a non-strict inequality. -/
def refinePair (s : IntervalArithmetic.Store) (fuel : Nat) (a b : Scalar) (equal : Bool) : IntervalArithmetic.Store :=
  let l := amendLeft (rangeOf s fuel b) 0 equal
  let r := amendRight (rangeOf s fuel a) 0 equal
  narrow (narrow s a l) b r

theorem pair_valid {s : IntervalArithmetic.Store} {v : Nat → Int} {a b : Scalar} {equal : Bool}
    (fuel : Nat) (ok : Consistent v s) (le : a.value v ≤ b.value v)
    (eq : equal = true → a.value v = b.value v) : Consistent v (refinePair s fuel a b equal) := by
  obtain ⟨left,right⟩ := amended_valid _ _ _ _ 0 equal
    (rangeOf_valid ok fuel a) (rangeOf_valid ok fuel b) (by simpa using le) eq
  exact narrow_valid (narrow_valid ok left) right

/-- Unsupported premises leave the store unchanged. -/
def learn (names : Names) (fuel : Nat) (s : IntervalArithmetic.Store) : Raw → IntervalArithmetic.Store
  | .infixOp op a b =>
    match RawBounds.parse names fuel a, RawBounds.parse names fuel b with
    | some x, some y =>
      match op with
      | .eq => refinePair s fuel x.scalar y.scalar true
      | .le => refinePair s fuel x.scalar y.scalar false
      | _ => s
    | _, _ => s
  | _ => s

theorem learn_valid [Meaning] {s : IntervalArithmetic.Store} {v : Nat → Int} {names : Names} {fuel : Nat}
    {env : RawGround.Env} {p : Raw} (ok : Consistent v s) (bound : RawBounds.Matches names env v)
    (holds : raws (fuel+1) p env = some (.p true)) :
    Consistent v (learn names fuel s p) := by
  cases p <;> try exact ok
  case infixOp op a b =>
    simp only [learn]
    cases hx : RawBounds.parse names fuel a with
    | none => exact ok
    | some x =>
      cases hy : RawBounds.parse names fuel b with
      | none => exact ok
      | some y =>
        rw [rawNumbers (x.sound env v bound) (y.sound env v bound)] at holds
        cases op <;> try exact ok
        case eq =>
          have eq : x.scalar.value v = y.scalar.value v := by
            simpa [RawGround.intSource] using holds
          exact pair_valid fuel ok (by simp [eq]) (fun _ => eq)
        case le =>
          have le : x.scalar.value v ≤ y.scalar.value v := by
            simpa [RawGround.intSource] using holds
          exact pair_valid fuel ok le (by simp)

theorem scan_valid [Meaning] {s : IntervalArithmetic.Store} {v : Nat → Int} {names : Names} {fuel : Nat}
    {env : RawGround.Env} {ps : List Raw} (ok : Consistent v s) (bound : RawBounds.Matches names env v)
    (holds : ∀ p ∈ ps, raws (fuel+1) p env = some (.p true)) :
    Consistent v (ps.foldl (learn names fuel) s) := by
  induction ps generalizing s with
  | nil => exact ok
  | cons p ps ih =>
    exact ih (learn_valid ok bound (holds p (by simp))) fun q inside => holds q (by simp [inside])


def compareClaim (names : Names) (s : IntervalArithmetic.Store) (fuel : Nat) : (t : Raw) → Option
    (PLift (∀ env v, RawBounds.Matches names env v → Consistent v s → raws (fuel+1) t env = some (.p true)))
  | .infixOp k a b => do
    let ⟨r,h⟩ ← RawBounds.relation k
    let x ← RawBounds.parse names fuel a
    let y ← RawBounds.parse names fuel b
    if ok : compareRanges (rangeOf s fuel x.scalar) (rangeOf s fuel y.scalar) r then
      return ⟨by
        intro env v bound good
        exact h ▸ RawBounds.comparison r x y env v bound
          (compare_sound r _ _ _ _ (rangeOf_valid good fuel x.scalar) (rangeOf_valid good fuel y.scalar) ok)⟩
    else none
  | _ => none

open RawGround in
def formula (names : Names) (s : IntervalArithmetic.Store) : (f : Nat) → (t : Raw) → Option
    (PLift (∀ env v, RawBounds.Matches names env v → Consistent v s → raws (f+1) t env = some (.p true)))
  | 0,t => compareClaim names s 0 t
  | f+1,.infixOp .and x y => do
    let left ← formula names s f x
    let right ← formula names s f y
    return ⟨by
      intro env v bound good
      change (raws (f+1) x env).bind (fun a => match early .and a with
        | some z => some z | none => (raws (f+1) y env).bind (combine (evaluator sourceInstruction) .and a)) = _
      rw [left.down env v bound good,right.down env v bound good]
      rfl⟩
  | f+1,t => compareClaim names s (f+1) t

def establish (q : Question) (fuel : Nat) : Bool := Id.run do
  let some table := MixedDeclarations.initialize q.decls q.premises.length | return false
  let names := RawBounds.integers table
  let s := q.premises.foldl (learn names fuel) (fun _ => unknown)
  return (formula names s fuel q.claim).isSome

theorem established [Meaning] {q : Question} {fuel : Nat} (ok : establish q fuel = true) : q.Holds (fuel+1) := by
  intro rho typed hyps
  cases built : MixedDeclarations.initialize q.decls q.premises.length with
  | none => simp [establish,built] at ok
  | some table =>
    let names := RawBounds.integers table
    let s := q.premises.foldl (learn names fuel) (fun _ => unknown)
    have found : (formula names s fuel q.claim).isSome := by simpa [establish,built] using ok
    have bound := RawBounds.source_binding _ _ _ built rho typed
    have good := scan_valid (s := fun _ => unknown) (fun _ => unknown_contains _) bound hyps
    exact ((formula names s fuel q.claim).get found).down _ _ bound good

variable (k : DirectAffineGoal.Kernel)

def replay (c : Certificate) (q : Question) : Option Unit :=
  match c.depth with
  | 0 => none
  | f+1 => EvidenceReplay.accept EvidenceRead.read EvidenceWire.canonical BoundsReceipt.route
      (MixedReceipt.invoke k c.kernelFuel) c.expected (establish q f) c.bytes

theorem replayed [Meaning] {c : Certificate} {q : Question} (ok : replay k c q = some ()) : q.Holds c.depth := by
  unfold replay at ok
  match h : c.depth with
  | 0 => rw [h] at ok; contradiction
  | f+1 =>
    rw [h] at ok
    obtain ⟨e,ms,success,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ ok
    exact established (BoundsReceipt.selected _ e ms success.regenerated).2

def covers (c : Certificate) (g : Obligation) : Bool :=
  match question c.ids c.keep c.depth g with
  | some q => decide (replay k c q = some ())
  | none => false

theorem certified [Meaning] {p : Program} {c : Certificate} {g : Obligation} (ok : covers k c g = true) : g.Valid p := by
  unfold covers at ok
  split at ok
  · rename_i q made
    exact transfers made (replayed k (of_decide_eq_true ok))
  · contradiction

#print axioms replayed
#print axioms certified

/-- A shortcut for reducing real receipt bytes in the kernel. The canonical
    wire theorem proves the result of the very same reader used by replay. -/
def wire (x : EvidenceReplay.Expected) (w : BitVec 64) : EvidenceReplay.Cert :=
  ⟨x, .bounds, [], [], [], [[w]], false⟩

theorem reduced {x : EvidenceReplay.Expected} {bytes : Bytes} {w : BitVec 64} (proved : Bool)
    (base : x.base.length = 32) (goal : x.goal.length = 32)
    (enc : EvidenceWire.canonical (wire x w) = some bytes) :
    EvidenceReplay.accept EvidenceRead.read EvidenceWire.canonical BoundsReceipt.route
      (MixedReceipt.invoke k 16384) x proved bytes =
      (if proved && MixedReceipt.invoke k 16384 [[-1]] [w] then some () else none) := by
  have read := EvidenceRoundtrip.read_canonical (wire x w) _ base goal enc
  have short : bytes.length ≤ EvidenceSource.byteLimit := by
    simp only [EvidenceWire.canonical, bind, Option.bind_eq_some_iff] at enc
    obtain ⟨_,_,_,short,eq⟩ := enc
    rw [← Option.some.inj eq]
    by_cases h : (EvidenceWire.render (wire x w)).length ≤ EvidenceSource.byteLimit
    · exact h
    · simp [guard, h] at short
  have fields : EvidenceSource.identityFields.all (EvidenceReplay.matchesField (wire x w).toExpected x) = true := by
    simp [EvidenceSource.identityFields, EvidenceReplay.matchesField, wire]
  unfold EvidenceReplay.accept
  simp only [read, enc, fields, bind, Option.bind_some, guard, short, if_true, pure, beq_self_eq_true]
  cases proved <;> simp [wire, EvidenceReplay.regen, BoundsReceipt.route, EvidenceSource.kind, guard]
  rfl

theorem accepted {q : Question} {x : EvidenceReplay.Expected} {bytes : Bytes} {w : BitVec 64}
    (base : x.base.length = 32) (goal : x.goal.length = 32)
    (enc : EvidenceWire.canonical (wire x w) = some bytes)
    (claim : establish q 7 = true) (invoked : MixedReceipt.invoke k 16384 [[-1]] [w] = true) :
    replay k {depth := 8, kernelFuel := 16384, expected := x, bytes} q = some () := by
  change EvidenceReplay.accept _ _ _ (MixedReceipt.invoke k 16384) x (establish q 7) bytes = _
  rw [reduced k _ base goal enc,claim,invoked]
  rfl

#print axioms accepted

end Makoto.S1.Raw.Full.Goal.Cert.Bounds.Product
