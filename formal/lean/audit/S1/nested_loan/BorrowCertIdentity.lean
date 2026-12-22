import BorrowCertFamily
import CoreVCNativeSHA

/-! Cross-check the archive in the Lean VM. The acceptance proofs in
BorrowCertFamily do not assume the result of this computation. This theorem
states exactly what the additional executable check establishes for any
parsed fields. JSON decoding and SHA standard conformance remain external. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Identity
open NativeProof EvidenceReplay
open Makoto.S1.CoreVC.Native.SHA256

def ordered {α : Type} (r : Bundle α) :=
  [r.g1,r.g2,r.g3,r.g4,r.g5,r.g6,r.g7,r.g8,r.g9,r.g10,r.g11,r.g12,r.g13,r.g14,r.g15,r.g16]

private def utf8 (s : String) := s.toUTF8.data.toList
def spell (s : Bytes) := EvidenceDigest.spelling s
def hash (domain : String) (payload : Bytes) := (tagged domain payload).map spell

def pack (raw : Bytes) : Windows.CoreBytes.Bytes :=
  (raw.length,raw.foldr (fun b n => b.toNat + (n <<< 8)) 0)

structure Input where
  core : Bytes
  definitions : Bytes
  prelude : Bytes
  statements : List (String × String)
  evidence : List Bytes

structure Manifest where
  core : String
  definitions : String
  prelude : String
  build : String
  base : String
  rows : List (String × String × String)

private def payload (fields : List (String × String)) :=
  utf8 (EvidenceWire.obj (fields.map (fun (k,v) => EvidenceWire.member k v)))

def goal (m : Manifest) (statement : String) :=
  payload [("definitions",EvidenceWire.quoted m.definitions),("prelude",EvidenceWire.quoted m.prelude),
           ("rules","2"),("statement",EvidenceWire.quoted statement)]

def base (m : Manifest) :=
  let entries := m.rows.map (fun (name,key,_) =>
    EvidenceWire.array [EvidenceWire.quoted name,EvidenceWire.quoted key])
  payload [("definitions",EvidenceWire.quoted m.definitions),("goals",EvidenceWire.array entries),
    ("kernel",EvidenceWire.quoted m.build),("prelude",EvidenceWire.quoted m.prelude),("support","[]")]

def computed (a : Input) (m : Manifest) :=
  a.statements.map fun (name,statement) => (name,hash "goal" (goal m statement))

def listed (m : Manifest) :=
  m.rows.map fun (name,key,_) => (name,some key)

def fileKeys (m : Manifest) :=
  m.rows.map fun (_,_,key) => some key

def matchesAll (a : Input) (m : Manifest) (r : Release) : Bool :=
  decide (pack a.core = r.core ∧
    a.evidence = ordered r.files ∧
    hash "core" a.core = some m.core ∧
    hash "prelude" a.prelude = some m.prelude ∧
    hash "definitions" a.definitions = some m.definitions ∧
    computed a m = listed m ∧
    hash "base" (base m) = some m.base ∧
    a.evidence.map (hash "evidence") = fileKeys m ∧
    (ordered r.identities).map (fun e => (e.id,some (spell e.goal))) = listed m ∧
    (ordered r.identities).map (fun e => spell e.base) = List.replicate 16 m.base)

theorem linked {k : Nat} {r : Release} {a : Input} {m : Manifest}
    (small : k < 6) (archived : published k = some r) (ok : matchesAll a m r = true) :
    Proven k r ∧ pack a.core = r.core ∧ a.evidence = ordered r.files ∧
    hash "core" a.core = some m.core ∧ hash "prelude" a.prelude = some m.prelude ∧
    hash "definitions" a.definitions = some m.definitions ∧
    computed a m = listed m ∧ hash "base" (base m) = some m.base ∧
    a.evidence.map (hash "evidence") = fileKeys m ∧
    (ordered r.identities).map (fun e => (e.id,some (spell e.goal))) = listed m ∧
    (ordered r.identities).map (fun e => spell e.base) = List.replicate 16 m.base := by
  obtain ⟨observed,fixed,valid⟩ := allIndices small
  rw [archived] at fixed
  cases fixed
  exact ⟨valid,of_decide_eq_true ok⟩

end Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Identity
