import LoanRecognizeReleaseIndex

/-! Re-express the ordered goals directly as UTF-8 bytes. Reduction on
large nested String concatenations can exhaust the kernel budget. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined.Third
open NativeProof EvidenceReplay Windows
set_option autoImplicit false
set_option maxHeartbeats 10000000

def renderEntry (row : String × String × String) :=
  EvidenceWire.array [EvidenceWire.quoted row.1,EvidenceWire.quoted row.2.1]

def octetEntry (row : String × String × String) :=
  utf8 "[" ++ utf8 "\"" ++ escaped row.1.toList ++ utf8 "\"" ++ utf8 "," ++
  utf8 "\"" ++ escaped row.2.1.toList ++ utf8 "\"" ++ utf8 "]"

theorem rowBytes (row : String × String × String) : utf8 (renderEntry row) = octetEntry row := by
  simp only [renderEntry,EvidenceWire.array,EvidenceWire.quoted,String.intercalate_cons_cons,
    String.intercalate_singleton,append,quote,octetEntry,List.append_assoc]

def octetRows : List (String × String × String) → Bytes
  | [] => []
  | [x] => octetEntry x
  | x::y::ys => octetEntry x ++ utf8 "," ++ octetRows (y::ys)

theorem rowsBytes (rows : List (String × String × String)) :
    utf8 (",".intercalate (rows.map renderEntry)) = octetRows rows := by
  induction rows with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil =>
      rw [List.map_cons,List.map_nil,String.intercalate_singleton,rowBytes,octetRows]
    | cons y ys =>
      rw [List.map_cons,List.map_cons,String.intercalate_cons_cons,append,append,rowBytes]
      rw [List.map_cons] at ih
      rw [ih,octetRows]

def firstPart (m : Identity.Manifest) :=
  "{" ++ EvidenceWire.member "definitions" (EvidenceWire.quoted m.definitions) ++ "," ++
    EvidenceWire.quoted "goals" ++ ":" ++ "["

def lastPart (m : Identity.Manifest) :=
  "]" ++ "," ++ EvidenceWire.member "kernel" (EvidenceWire.quoted m.build) ++ "," ++
    EvidenceWire.member "prelude" (EvidenceWire.quoted m.prelude) ++ "," ++
    EvidenceWire.member "support" "[]" ++ "}"

theorem orderedBytes (m : Identity.Manifest) :
    Identity.base m = utf8 (firstPart m) ++ octetRows m.rows ++ utf8 (lastPart m) := by
  have form : Identity.base m = utf8 (firstPart m ++ ",".intercalate (m.rows.map renderEntry) ++
                                      lastPart m) := by
    change utf8 (EvidenceWire.obj [EvidenceWire.member "definitions" (EvidenceWire.quoted m.definitions),
      EvidenceWire.member "goals" (EvidenceWire.array (m.rows.map renderEntry)),
      EvidenceWire.member "kernel" (EvidenceWire.quoted m.build),
      EvidenceWire.member "prelude" (EvidenceWire.quoted m.prelude),
      EvidenceWire.member "support" "[]"]) = _
    simp only [firstPart,lastPart,EvidenceWire.obj,EvidenceWire.member,EvidenceWire.array,
      String.intercalate_cons_cons,String.intercalate_singleton,String.append_assoc]
  rw [form,append,append,rowsBytes]

end Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined.Third
