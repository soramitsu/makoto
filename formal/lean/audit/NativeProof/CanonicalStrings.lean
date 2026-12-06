import audit.NativeProof.EvidenceString
import audit.NativeProof.CanonicalStringSource

namespace NativeProof.CanonicalStrings
open CanonicalStringSource EvidenceWire

private theorem control (n : Nat) (small : n < 32) : fragment (Char.ofNat n) = escape (Char.ofNat n) := by
  iterate 32
    cases n
    case zero => rfl
    rename_i n
  omega

theorem character (c : Char) : fragment c = escape c := by
  by_cases small : c.toNat < 32
  · simpa using control c.toNat small
  · by_cases quote : c.toNat = 34
    · have h : c = '"' := Char.toNat_inj.mp quote
      rw [h]; rfl
    · by_cases slash : c.toNat = 92
      · have h : c = '\\' := Char.toNat_inj.mp slash
        rw [h]; rfl
      · have large : 32 ≤ c.toNat := by omega
        have f : fragment c = String.singleton c := by
          unfold fragment
          split <;> first | rfl | omega
        rw [f]
        unfold escape
        split <;> first | contradiction | omega | simp [small]

/-- The matched Rust loop visits scalars in order and appends to an existing
string. Its accumulated bytes agree for arbitrary text and arbitrary prefixes. -/
theorem accumulated (cs : List Char) (acc : String) :
    cs.foldl (fun s c => s ++ fragment c) acc = acc ++ String.join (cs.map escape) := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons,ih,character]
    simp [String.append_assoc]

def write (s acc : String) :=
  s.toList.foldl (fun out c => out ++ fragment c) (acc ++ "\"") ++ "\""

theorem writer (s acc : String) : write s acc = acc ++ quoted s := by
  simp [write,accumulated,quoted,String.append_assoc]

theorem recovered (s : String) (rest : EvidenceRead.Input) :
    EvidenceRead.stringValue ((write s "").toList ++ rest) = some (s,rest) := by
  simpa [writer] using EvidenceString.quoted_roundtrip s rest

end NativeProof.CanonicalStrings
