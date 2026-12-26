import DataPackage
import DataCertSteps
import ProductBounds

/-! A finite table of direct and bounds certificates. A stop hint proposes a shorter
    branch when some weight vector already contradicts the rows on the path.
    Its arithmetic and its choice of width are untrusted. Every resulting
    branch must still pass the audited checker with its own original weights. -/
namespace Makoto.S1.Raw.Full.Goal.Package
open Schema NativeProof Cert
set_option autoImplicit false

private def stop (width : Nat) (ws : List EvidenceReplay.Weights) (ms : Prefix.Marks) : Bool :=
  ws.any fun w =>
    if w.length != ms.length then false else
    let terms := ms.zip w
    let column := fun (i : Nat) => terms.foldl (fun (s : Int) (m,z) =>
      if z = 0 then s else s + z.toNat * (if m.2 then m.1 i else (if i = 0 then -1 else 0) - m.1 i)) 0
    column 0 < 0 && (List.range width).all fun i => column (i+1) == 0

/-- The arithmetic proof uses the question regenerated from the obligation.
    Checking release identifiers against the Ofuda is separate. -/
def fromFile (bytes : Bytes) (g : Obligation) : Option (Bool × Certificate) := do
  let e ← EvidenceRead.read bytes
  let endAt := stop (g.binders.length + 1) e.weights
  let bounds := decide (e.translation = .bounds)
  guard (bounds || decide (e.translation = .direct))
  let c : Certificate := {
    bytes, expected := e.toExpected, depth := if bounds then 8 else 32
    fuel := 16384, kernelFuel := 300000, hints := ⟨endAt, fun _ => endAt, fun _ => false⟩
  }
  return (bounds,c)

def files : Replay Bytes where
  check bs g := (fromFile bs g).any fun (bounds,c) =>
    if bounds then Bounds.Product.covers Steps.checker c g else c.covers Steps.checker g
  sound := by
    intro _ p bs g ok
    cases made : fromFile bs g with
    | none => simp [made] at ok
    | some pair =>
      obtain ⟨b,c⟩ := pair
      cases b with
      | false => exact certified (by simpa [made] using ok : c.covers Steps.checker g = true)
      | true =>
        exact Bounds.Product.certified Steps.checker
          (by simpa [made] using ok : Bounds.Product.covers Steps.checker c g = true)

/-- Avoid recursion on the whole byte list in the interpreter. -/
def verifyFiles (bytes : Bytes) (rows : List (List Bytes)) : Option Program := do
  let fuel := bytes.length + 1
  let tree ← jsonAt fuel bytes
  guard (Windows.CoreBytes.encode fuel tree = some (packQuick bytes))
  let p ← Schema.decode tree
  guard (Calls.accepts handed p && layered p && table files p rows)
  return p

theorem filesEq (bytes : Bytes) (rows : List (List Bytes)) :
    verifyFiles bytes rows = verify files bytes rows := by
  simp only [verifyFiles,verify,verifyAt,decodeAt,packQuickEq,bind_assoc]

theorem filesCorrect [Meaning] {bytes : Bytes} {rows : List (List Bytes)} {p : Program}
    (ok : verifyFiles bytes rows = some p) : (∀ q, Represents bytes q ↔ q = p) ∧ Correct p := by
  rw [filesEq] at ok
  exact correct ok

#print axioms filesCorrect
end Makoto.S1.Raw.Full.Goal.Package
