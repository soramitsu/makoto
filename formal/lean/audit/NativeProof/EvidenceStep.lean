import audit.NativeProof.EvidenceRead

namespace NativeProof.EvidenceStep
open Lean EvidenceRead EvidenceSource

def integerValue (z : Int) : Json := .num (JsonNumber.fromInt z)

def payload : Payload → Json
  | .text s => .str s
  | .num i => integerValue i
  | .pair a b => .arr #[integerValue a, integerValue b]

def asJson (s : Step) : Json :=
  let (tag, arg) := stepEncoding s
  match arg with
  | none => .str tag
  | some v => Json.mkObj [(tag,payload v)]

theorem unsigned_inverse (x : BitVec w) : unsigned w (integerValue x.toNat) = some x := by
  change (guard (x.toNat < 2^w) >>= fun _ => some (BitVec.ofNat w x.toNat)) = _
  simp [x.isLt,guard]

private theorem signed_guard (x : BitVec 16) :
    (-32768 ≤ x.toInt && x.toInt < 32768) = true := by
  have lo := BitVec.le_toInt x
  have hi := BitVec.toInt_lt (x := x)
  change -32768 ≤ x.toInt at lo
  change x.toInt < 32768 at hi
  simp [lo,hi]

private theorem argument (f : BitVec 16 → Step) (x : BitVec 16) :
    (unsigned 16 (integerValue x.toNat) >>= fun a => some (f a)) = some (f x) := by
  rw [unsigned_inverse]; rfl

/-- Recover every payload at its declared Rust width, including negative
existential witnesses and both independent arguments of specialization. -/
theorem step_inverse (s : Step) : step (asJson s) = some s := by
  cases s <;> first | rfl | skip
  case «by» sel =>
    change (selector (selectorName sel) >>= fun a => some (Step.by a)) = _
    rw [selector_inverse]
    rfl
  case specialize a b =>
    change (do
      let xs ← ([integerValue a.toNat, integerValue b.toNat] : List Json).mapM (unsigned 16)
      let [x,y] := xs | none
      return Step.specialize x y) = _
    simp [List.mapM_cons,unsigned_inverse]
  case «exists» a =>
    change (guard (-32768 ≤ a.toInt && a.toInt < 32768) >>= fun _ =>
      some (Step.exists (BitVec.ofInt 16 a.toInt))) = _
    simp [signed_guard,guard]
  case split x => exact argument Step.split x
  case premise x => exact argument Step.premise x
  case witnessVar x => exact argument Step.witnessVar x
  case call x => exact argument Step.call x
  case condition x => exact argument Step.condition x

end NativeProof.EvidenceStep
