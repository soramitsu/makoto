import audit.NativeProof.EvidenceRead
import Init.Data.String.Lemmas.Intercalate

namespace NativeProof.EvidenceDigest
open EvidenceRead EvidenceWire EvidenceReplay

private def pair (c : UInt8) := match (byteHex c.toNat).toList with
  | [hi,lo] => (do
      let high ← hexValue hi
      let low ← hexValue lo
      return (16 * high + low).toUInt8) == some c
  | _ => false

private theorem one (c : UInt8) : pair c = true := by
  have all : ∀ n : Fin 256, pair n.val.toUInt8 = true := by decide +kernel
  have observed := all c.toFin
  change pair c.toNat.toUInt8 = true at observed
  simpa using observed

private def digits (bs : Bytes) := bs.flatMap (fun b => (byteHex b.toNat).toList)

private theorem unpack (bs : Bytes) :
    hexPairs (digits bs) = some bs ∧ (digits bs).length = 2 * bs.length := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    have h := one b
    unfold pair at h
    split at h
    next hi lo chosen =>
      simp only [beq_iff_eq] at h
      simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
      obtain ⟨high,hh,low,hl,byte⟩ := h
      have eqn : digits (b::bs) = hi :: lo :: digits bs := by simp [digits,chosen]
      rw [eqn]
      constructor
      · simp only [hexPairs,hh,hl,ih.1]
        change some ((16 * high + low).toUInt8 :: bs) = some (b :: bs)
        rw [byte]
      · simp [ih.2]; omega
    next => contradiction

def spelling (bs : Bytes) := "sha256:" ++ String.join (bs.map (fun b => byteHex b.toNat))

theorem hash_quoted (bs : Bytes) : quoted (spelling bs) = hashString bs := rfl

theorem digest_roundtrip (bs : Bytes) (width : bs.length = 32) :
    digest (.str (spelling bs)) = some bs := by
  obtain ⟨ok,sz⟩ := unpack bs
  have chars : (spelling bs).toList = "sha256:".toList ++ digits bs := by
    simp [spelling,String.toList_join,digits,List.flatMap_map]
  have bound : (spelling bs).length = 71 := by
    rw [← String.length_toList,chars,List.length_append,sz,width]; decide
  have pref : (spelling bs).startsWith "sha256:" = true := by simp [spelling]
  change (guard ((spelling bs).startsWith "sha256:" && (spelling bs).length == 71) >>=
    fun _ => hexPairs ((spelling bs).toList.drop 7)) = some bs
  rw [pref,bound,chars]
  exact ok

end NativeProof.EvidenceDigest
