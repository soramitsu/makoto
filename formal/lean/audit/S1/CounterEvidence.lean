import AggregateLedger

/-! Observe the supplied production matrices without trusting them as
    a derivation from the statement. The claim here is refutation of the
    exact signed inputs and identity of the canonical evidence. Counter
    execution has an independent proof from decoded Core. -/
namespace Makoto.S1.Counter.Evidence
open NativeProof EvidenceReplay EvidenceSource CoreVC.Native
open Loans.Nested.Borrow.Sequence.Certificates
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

structure Input where
  name : String
  kind : String
  statement : String
  selector : Selector
  width : Nat
  signed : List (List (List Int))

def Input.rows (g : Input) : Branches :=
  g.signed.map fun matrix => matrix.map fun row j => row[j]?.getD 0

def Input.field (g : Input) :=
  g.name == "main::fan#s3.precondition.1" || g.name == "main::fan#s3.precondition.2"

def Input.expected (g : Input) (base digest : Bytes) : Expected :=
  ⟨if g.field then fieldSlice else profile4,base,g.name,digest⟩

def Input.wellFormed (g : Input) :=
  let shape := g.signed.all fun matrix => matrix.all fun r => r.length == g.width+1
  shape && (match g.selector with
    | .direct => true
    | .bounds | .congruence => !g.field
    | _ => false)

abbrev Bound (base : Bytes) (g : Input) (r : Receipt) (c : Cert) :=
  c.toExpected = g.expected base r.digest ∧ c.translation = g.selector ∧
  c.prepared = g.field ∧ EvidenceWire.canonical c = some r.bytes ∧
  EvidencePreparation.select profile4 c.profile c.prepared =
    some (if g.field then .field_slice else .original)

def one (base : Bytes) (g : Input) (r : Receipt) :=
  match EvidenceRead.read r.bytes with
  | none => false
  | some c => g.wellFormed && decide (Bound base g r c) &&
    MixedReceipt.check kernel 32768 g.width g.rows c.weights

def Replayed (base : Bytes) (g : Input) (r : Receipt) :=
  g.wellFormed = true ∧
  (∃ c, EvidenceRead.read r.bytes = some c ∧ Bound base g r c ∧
    MixedReceipt.check kernel 32768 g.width g.rows c.weights = true) ∧
  ∀ xs : List Int, xs.length = g.width → TranslateRoots.Refutes xs g.rows

theorem replayed {base : Bytes} {g : Input} {r : Receipt} (ok : one base g r = true) :
    Replayed base g r := by
  unfold one at ok
  split at ok <;> try contradiction
  rename_i c read
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨shape,matchEq⟩,ran⟩ := ok
  refine ⟨shape,⟨c,read,matchEq,ran⟩,?_⟩
  intro xs width
  exact DirectAffineGoal.accepted_refutes kernel xs g.rows
    (width.symm ▸ MixedReceipt.accepted kernel _ _ _ _ ran)

def series (base : Bytes) : List Input → List Receipt → Bool
  | [],[] => true
  | g::gs,r::rs => one base g r && series base gs rs
  | _,_ => false

def Every (base : Bytes) (gs : List Input) (rs : List Receipt) :=
  gs.length = rs.length ∧ ∀ (i : Nat) g, gs[i]? = some g →
    ∃ r, rs[i]? = some r ∧ Replayed base g r

theorem every {base : Bytes} {gs : List Input} {rs : List Receipt}
    (ok : series base gs rs = true) : Every base gs rs := by
  induction gs generalizing rs with
  | nil => cases rs <;> first | contradiction | exact ⟨rfl,by simp⟩
  | cons g gs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨yes,next⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨len,all⟩ := ih next
      refine ⟨by simp [len],?_⟩
      intro i q seen
      cases i with
      | zero => cases seen; exact ⟨_,rfl,replayed yes⟩
      | succ i => exact all i q seen

#print axioms replayed
#print axioms every
end Makoto.S1.Counter.Evidence
