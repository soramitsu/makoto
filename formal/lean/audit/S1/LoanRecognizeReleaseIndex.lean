import LoanRecognizeRefuse

/-! Read the S0 logical header and the ordered proved rows. The release
label is a separate argument to the byte reader. Neither the artifact
nor the policy verdict is interpreted as a mathematical premise. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open CoreVC.Native.Verify
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 65536

structure Stream where
  ofuda : Bytes
  input : Identity.Input

def proper (doc : J) (rows : List J) :=
  let key := "par" ++ "tial"
  let pub := CoreVC.Native.Published.names
  pub doc == ["artifact","assumptions","base","capabilities","codegen","core","definitions",
    "edition","entry_points","environment","examples","interfaces","intrinsics","obligations",
    "ofuda","package","package_policy",key,"sources","stage","summary","toolchain"] &&
  Link.count doc "ofuda" == some 1 && Link.text doc "edition" == some "2027" &&
  Link.text doc "stage" == some "S0" &&
  CoreVC.Native.Published.empty doc "assumptions" && CoreVC.Native.Published.empty doc key &&
  CoreVC.Native.Published.empty doc "intrinsics" && CoreVC.Native.Published.profile doc &&
  CoreVC.Native.Published.balanced doc rows.length && !rows.isEmpty &&
  rows.all CoreVC.Native.Published.cleanRow

def ledger (doc : J) : Option Identity.Manifest := do
  let entries ← Link.array doc "obligations"
  guard (proper doc entries)
  let tool ← CoreJson.field doc "toolchain"
  let rows ← entries.mapM Link.row
  return ⟨← Link.text doc "core",← Link.text doc "definitions",← Link.text tool "prelude",
          ← Link.text tool "build",← Link.text doc "base",rows⟩

def names (m : Identity.Manifest) := m.rows.map Prod.fst
def keys (m : Identity.Manifest) := m.rows.map (fun x => x.2.2)
def declared (cs : List Cert) :=
  cs.map (fun c => (c.id,some (Identity.spell c.goal)))

def selected (c : Cert) :=
  EvidencePreparation.select EvidenceSource.profile4 c.profile c.prepared

def allowed : Option EvidencePreparation.Mode → Bool
  | some .original | some .field_slice => true
  | _ => false

abbrev Matched (label : String) (x : Stream) (m : Identity.Manifest) (cs : List Cert) : Prop :=
  Identity.hash "ofuda" x.ofuda = some label ∧
  Identity.hash "core" x.input.core = some m.core ∧
  Identity.hash "definitions" x.input.definitions = some m.definitions ∧
  Identity.hash "prelude" x.input.prelude = some m.prelude ∧
  Identity.hash "base" (Identity.base m) = some m.base ∧
  Identity.computed x.input m = Identity.listed m ∧
  x.input.evidence.map (Identity.hash "evidence") = Identity.fileKeys m ∧
  cs.map EvidenceWire.canonical = x.input.evidence.map some ∧
  declared cs = Identity.listed m ∧
  cs.map (fun c => Identity.spell c.base) = List.replicate m.rows.length m.base ∧
  (cs.map selected).all allowed = true ∧ (names m).Nodup ∧ (keys m).Nodup

def authenticate (label : String) (x : Stream) (doc : J) : Option Identity.Manifest := do
  guard (CoreBytes.encode 64 doc = some (Identity.pack x.ofuda))
  let m ← ledger doc
  let cs ← x.input.evidence.mapM EvidenceRead.read
  guard (Matched label x m cs)
  return m

def inspect (label : String) (x : Stream) (doc tree : J) : Option Shape := do
  let _ ← authenticate label x doc
  checkTree (Identity.pack x.input.core) tree

def read (label : String) (x : Stream) : Option Shape := do
  let doc ← parse 64 x.ofuda
  let tree ← parse 256 x.input.core
  inspect label x doc tree

variable {label : String} {x : Stream} {m : Identity.Manifest} {cs : List Cert}
  {doc tree : J} {a : Shape}

theorem authenticate_iff : authenticate label x doc = some m ↔
    CoreBytes.encode 64 doc = some (Identity.pack x.ofuda) ∧ ledger doc = some m ∧
    ∃ certs, x.input.evidence.mapM EvidenceRead.read = some certs ∧ Matched label x m certs := by
  simp only [authenticate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨_,enc,h,manifest,certs,parsed,_,valid,rfl⟩
    simp only [guard] at enc valid
    split at enc <;> try contradiction
    split at valid <;> try contradiction
    exact ⟨by assumption,manifest,certs,parsed,by assumption⟩
  · rintro ⟨enc,manifest,certs,parsed,valid⟩
    exact ⟨(),by simp only [guard,if_pos enc]; rfl,_,manifest,_,parsed,(),
      by simp only [guard,if_pos valid]; rfl,rfl⟩

theorem inspect_iff : inspect label x doc tree = some a ↔
    (∃ h, authenticate label x doc = some h) ∧ checkTree (Identity.pack x.input.core) tree = some a := by
  simp [inspect,Option.bind_eq_some_iff]

theorem read_iff : read label x = some a ↔
    ∃ header body, parse 64 x.ofuda = some header ∧ parse 256 x.input.core = some body ∧
      inspect label x header body = some a := by
  simp [read,Option.bind_eq_some_iff]

theorem samePack (xs : Bytes) : Identity.pack xs = packBytes xs := by
  unfold Identity.pack packBytes
  congr 1
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldr_cons,little,ih,Nat.shiftLeft_eq]
    rw [Nat.mul_comm]

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize.Issuance
