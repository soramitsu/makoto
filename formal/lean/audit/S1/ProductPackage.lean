import DataPackage
import ProductBounds
import ProductReplay

/-! One table for all five selectors emitted for the nested product loops.
    The supplied binder identities, scheduler hints and rule parameters are
    untrusted. Each successful route proves the original S1 obligation. -/
namespace Makoto.S1.Raw.Full.Goal.Package.Product
open Schema NativeProof
set_option autoImplicit false

inductive Route where
  | direct
  | bounds
  | loop (rule : Cert.Product.Rule) (matrices : List EvidenceReplay.Matrix)

structure Input where
  names : List Nat
  expected : EvidenceReplay.Expected
  bytes : Cert.Bytes
  route : Route

/-- Direct replay uses the scalar premise filter and one branch stop from
    DataCertVM. Both are hints to the sound direct checker. -/
private def flat : Term → Bool
  | .bin .mul (.int _) a | .bin .mul a (.int _) => flat a
  | .bin .mul _ _ => false
  | .bin _ a b | .word _ _ _ a b => flat a && flat b
  | .not a | .neg a | .bnot a | .test _ a | .pow a => flat a
  | .ite a b c => flat a && flat b && flat c
  | _ => true

private def opposed (width : Nat) (marks : Prefix.Marks) : Bool :=
  let columns := (List.range width).map (·+1)
  let signed := fun (m : NativeProof.Row × Bool) (i : Nat) => if m.2 then m.1 i else (if i = 0 then -1 else 0) - m.1 i
  let narrow := fun (m : NativeProof.Row × Bool) => columns.all fun i => m.1 i ≠ -(2^127 : Int)
  match marks.reverse with
  | [] => false
  | last::earlier => narrow last && columns.any (signed last · ≠ 0) && earlier.any fun m =>
      narrow m && columns.all (fun i => signed m i = -signed last i) && signed m 0 + signed last 0 < 0

def Input.ids (a : Input) (g : Obligation) (x : Nat) : Nat :=
  (a.names[g.binders.findIdx (·.id = x)]?).getD 0

def Input.check (a : Input) (g : Obligation) : Bool :=
  let c : Cert.Certificate :=
    {ids := a.ids g, depth := 8, kernelFuel := 16384, expected := a.expected, bytes := a.bytes}
  match a.route with
  | .direct =>
    let hints : Scheduler.Hints := ⟨opposed (g.binders.length+64),fun _ _ => false,fun _ => false⟩
    let direct := {c with depth := 32, keep := fun j => (g.hyps[j]?).all flat, hints}
    direct.covers Cert.Steps.checker g
  | .bounds => Cert.Bounds.Product.covers Cert.Steps.checker c g
  | .loop r ms => Cert.Product.covers r c ms g

theorem sound [Meaning] {p : Program} {a : Input} {g : Obligation} (ok : a.check g = true) : g.Valid p := by
  unfold Input.check at ok
  dsimp only at ok
  split at ok
  · exact Cert.certified ok
  · exact Cert.Bounds.Product.certified Cert.Steps.checker ok
  · exact Cert.Product.certified ok

def combined : Replay Input where
  check := Input.check
  sound := fun ok => sound ok

theorem productCorrect [Meaning] {bytes : List UInt8} {rows : List (List Input)} {p : Program}
    (ok : verify combined bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ Correct p :=
  correct ok

#print axioms sound
#print axioms productCorrect
end Makoto.S1.Raw.Full.Goal.Package.Product
