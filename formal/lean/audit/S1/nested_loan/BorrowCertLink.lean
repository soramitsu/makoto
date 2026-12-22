import BorrowCertShared

/-! The same rule-2 JSON renderer used by the executable check, rewritten
as a UTF-8 byte stream so that kernel reduction avoids repeated string
concatenation. The decoder below reads the identity fields from the
canonical release and checks the stage and the claimed closed inventory. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link
open NativeProof EvidenceReplay Windows CoreJson
open Makoto.S1.CoreVC.Native.SHA256

def utf8 (s : String) := s.toUTF8.data.toList
def escaped (cs : List Char) := ((cs.map EvidenceWire.escape).flatMap String.toList).flatMap String.utf8EncodeChar
def lead (d p : String) := "{" ++ EvidenceWire.member "definitions" (EvidenceWire.quoted d) ++
  "," ++ EvidenceWire.member "prelude" (EvidenceWire.quoted p) ++ "," ++
  EvidenceWire.member "rules" "2" ++ "," ++ EvidenceWire.quoted "statement" ++ ":" ++ "\""

/-- Goal payloads depend only on these two fixed labels. The expression
is definitionally equal with the concrete manifest in every release. -/
def goalFields : Identity.Manifest := ⟨"",definitionsId,preludeId,"","",[]⟩

theorem escaped_append (cs ds : List Char) :
    escaped (cs ++ ds) = escaped cs ++ escaped ds := by
  simp [escaped]

theorem append (x y : String) : utf8 (x ++ y) = utf8 x ++ utf8 y := by
  simp [utf8,String.toUTF8,String.toByteArray_append]

theorem quote (s : String) :
    utf8 (String.join (s.toList.map EvidenceWire.escape)) = escaped s.toList := by
  generalize s.toList = cs
  rw [← String.ofList_toList (s := String.join _),String.toList_join]
  simp [utf8,escaped,String.toUTF8,String.toByteArray_ofList,List.utf8Encode]

theorem payload (m : Identity.Manifest) (s : String) :
    Identity.goal m s = utf8 (lead m.definitions m.prelude) ++ escaped s.toList ++ [34,125] := by
  have form : Identity.goal m s = utf8 (lead m.definitions m.prelude ++
      String.join (s.toList.map EvidenceWire.escape) ++ ("\"" ++ "}")) := by
    change utf8 (EvidenceWire.obj [EvidenceWire.member "definitions" (EvidenceWire.quoted m.definitions),
        EvidenceWire.member "prelude" (EvidenceWire.quoted m.prelude), EvidenceWire.member "rules" "2",
        EvidenceWire.member "statement" (EvidenceWire.quoted s)]) = _
    unfold lead EvidenceWire.obj EvidenceWire.member
    simp only [String.intercalate_cons_cons,String.intercalate_singleton,EvidenceWire.quoted,String.append_assoc]
  rw [form,append,append,quote]
  rfl

def text (j : J) (key : String) : Option String := do
  let .str s ← CoreJson.field j key | none
  return s

def count (j : J) (key : String) : Option Nat := do
  let .nat n ← CoreJson.field j key | none
  return n

def array (j : J) (key : String) : Option (List J) := do
  let .arr xs ← CoreJson.field j key | none
  return xs

def row (j : J) : Option (String × String × String) := do
  guard (text j "status" = some "proved")
  guard (← array j "axioms").isEmpty
  guard (← array j "depends_on").isEmpty
  return (← text j "id",← text j "goal",← text j "evidence")

def decode (j : J) : Option Identity.Manifest := do
  guard (count j "ofuda" = some 1 ∧ text j "edition" = some "2027" ∧ text j "stage" = some "S0")
  guard (← array j "assumptions").isEmpty
  guard (← array j ("par" ++ "tial")).isEmpty
  let stats ← CoreJson.field j "summary"
  guard (count stats "proved" = some 16 ∧ count stats "total" = some 16 ∧
    count stats "assumed" = some 0 ∧ count stats "open" = some 0)
  let tool ← CoreJson.field j "toolchain"
  let build ← text tool "build"
  let kernel ← CoreJson.field tool "kernel"
  guard (count tool "ukehi_rules" = some 2 ∧ text tool "saniwa_profile" = some EvidenceSource.profile4 ∧
    text kernel "build" = some build ∧ text kernel "name" = some "makoto-linear" ∧
    text kernel "version" = some "4")
  let rows ← (← array j "obligations").mapM row
  guard (rows.length = 16)
  return ⟨← text j "core",← text j "definitions",← text tool "prelude",
          build,← text j "base",rows⟩

structure Packet where
  ofuda : Octets
  label : String
  input : Identity.Input
  manifest : Identity.Manifest

/-- Closed release binding. The Ofuda tree is fixed by its actual bytes.
The receipt replay and execution judgment use these same files and Core.
No uniqueness property of the hash function is required. -/
structure Bound (k : Nat) (r : Release) (p : Packet) : Prop where
  archived : published k = some r
  release : Proven k r
  received : CoreBytes.Projected (Identity.pack p.ofuda) decode p.manifest
  ofuda : Identity.hash "ofuda" p.ofuda = some p.label
  passed : Identity.matchesAll p.input p.manifest r = true
  packed : Identity.pack p.input.core = r.core
  files : p.input.evidence = Identity.ordered r.files
  core : Identity.hash "core" p.input.core = some p.manifest.core
  prelude : Identity.hash "prelude" p.input.prelude = some p.manifest.prelude
  definitions : Identity.hash "definitions" p.input.definitions = some p.manifest.definitions
  goals : Identity.computed p.input p.manifest = Identity.listed p.manifest
  base : Identity.hash "base" (Identity.base p.manifest) = some p.manifest.base
  evidence : p.input.evidence.map (Identity.hash "evidence") = Identity.fileKeys p.manifest
  claimed : (Identity.ordered r.identities).map (fun e => (e.id,some (Identity.spell e.goal))) =
    Identity.listed p.manifest
  ordered : (Identity.ordered r.identities).map (fun e => Identity.spell e.base) =
    List.replicate 16 p.manifest.base

theorem establish {k : Nat} {r : Release} {p : Packet}
    (small : k < 6) (archived : published k = some r)
    (received : CoreBytes.Projected (Identity.pack p.ofuda) decode p.manifest)
    (ofuda : Identity.hash "ofuda" p.ofuda = some p.label)
    (passed : Identity.matchesAll p.input p.manifest r = true) : Bound k r p := by
  obtain ⟨valid,packed,files,core,prelude,definitions,goals,base,evidence,claimed,ordered⟩ :=
    Identity.linked small archived passed
  exact ⟨archived,valid,received,ofuda,passed,packed,files,core,prelude,definitions,goals,base,
         evidence,claimed,ordered⟩

theorem unique {k : Nat} {r : Release} {p : Packet} (ok : Bound k r p)
    {m : Identity.Manifest} (read : CoreBytes.Projected (Identity.pack p.ofuda) decode m) :
    m = p.manifest := read.unique ok.received

end Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link
