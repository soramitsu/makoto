import audit.NativeProof.EvidenceRead
import Init.Data.Char.Lemmas
import Init.Data.String.Lemmas.Intercalate

namespace NativeProof.EvidenceString
open EvidenceWire EvidenceRead

set_option maxHeartbeats 2000000 in
private theorem control (n : Nat) (small : n < 32) (rest rev : Input) :
    stringBody ((escape (Char.ofNat n)).toList ++ rest) rev =
      stringBody rest (Char.ofNat n :: rev) := by
  iterate 32
    cases n
    case zero => rfl
    rename_i n
  omega

private theorem ordinary (c : Char) (lo : 32 ≤ c.toNat) (q : c.toNat ≠ 34)
    (b : c.toNat ≠ 92) (rest rev : Input) :
    stringBody ((escape c).toList ++ rest) rev = stringBody rest (c :: rev) := by
  have cq : c ≠ '"' := by intro h; apply q; rw [h]; rfl
  have cb : c ≠ '\\' := by intro h; apply b; rw [h]; rfl
  have e : escape c = String.singleton c := by
    unfold escape
    split <;> first | contradiction | omega | simp_all [Nat.not_lt.mpr lo]
  rw [e,String.toList_singleton,List.singleton_append]
  simp [stringBody,cb,lo,guard]

private theorem one (c : Char) (rest rev : Input) :
    stringBody ((escape c).toList ++ rest) rev = stringBody rest (c :: rev) := by
  by_cases low : c.toNat < 32
  · simpa using control c.toNat low rest rev
  by_cases q : c.toNat = 34
  · have h : c = '"' := Char.toNat_inj.mp q
    subst c; rfl
  by_cases b : c.toNat = 92
  · have h : c = '\\' := Char.toNat_inj.mp b
    subst c; rfl
  exact ordinary c (by omega) q b rest rev

private theorem body (cs tail rev : Input) :
    stringBody (cs.flatMap (fun c => (escape c).toList) ++ '"' :: tail) rev =
      some (String.ofList (rev.reverse ++ cs),tail) := by
  induction cs generalizing rev with
  | nil => simp [stringBody]
  | cons c cs ih =>
    simp only [List.flatMap_cons,List.append_assoc,one,ih,List.reverse_cons,
      List.singleton_append]

/-- Every Unicode name, including quotes, control characters and reverse
solidi, is recovered with the unconsumed suffix at its original position. -/
theorem quoted_roundtrip (s : String) (tail : Input) :
    stringValue ((quoted s).toList ++ tail) = some (s,tail) := by
  simp only [quoted,String.toList_append,String.toList_join,List.flatMap_map,List.append_assoc]
  change stringBody (s.toList.flatMap (fun c => (escape c).toList) ++ '"' :: tail) [] = _
  simpa using body s.toList tail []

end NativeProof.EvidenceString
