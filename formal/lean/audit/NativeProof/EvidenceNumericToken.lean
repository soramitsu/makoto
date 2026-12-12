import audit.NativeProof.EvidenceCollections
import audit.NativeProof.EvidenceNumber
import audit.NativeProof.EvidenceStep

namespace NativeProof.EvidenceNumericToken
open Lean EvidenceRead EvidenceCollections EvidenceStep

private theorem head (n : Nat) : ∃ c cs, n.repr.toList = c :: cs ∧ c.isDigit = true := by
  cases h : n.repr.toList with
  | nil => simp at h
  | cons c cs =>
    refine ⟨c,cs,rfl,?_⟩
    have mem : c ∈ n.repr.toList := by rw [h]; simp
    rw [Nat.toList_repr] at mem
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) mem

private theorem numeric (budget depth : Nat) (c : Char) (cs : Input) (dig : c.isDigit = true) :
    jsonValue budget depth (c :: cs) = integer false (c :: cs) := by
  apply jsonValue.eq_8
  all_goals intro rest eq; cases eq; contradiction

theorem natural_token (budget depth n : Nat) (fits : n < 10^19) :
    Token (jsonValue budget depth) (toString n) (integerValue n) := by
  obtain ⟨c,cs,hc,hd⟩ := head n
  constructor
  · exact ⟨c,cs,hc,fun eq => by subst c; contradiction,fun eq => by subst c; contradiction⟩
  · intro mark tail endMark
    have stop : mark.isDigit = false := by rcases endMark with rfl|rfl|rfl <;> decide
    have ok := EvidenceNumber.read_decimal false n fits mark tail stop
    change jsonValue budget depth (n.repr.toList ++ mark :: tail) = _
    rw [hc,List.cons_append,numeric _ _ _ _ hd,← List.cons_append,← hc]
    exact ok

theorem negative_token (budget depth n : Nat) (fits : n+1 < 10^19) :
    Token (jsonValue budget depth) (toString (Int.negSucc n)) (integerValue (Int.negSucc n)) := by
  have text : (toString (Int.negSucc n)).toList = '-' :: (n+1).repr.toList := by
    change ("-" ++ (n+1).repr).toList = _
    rw [String.toList_append]; rfl
  constructor
  · exact ⟨'-',_,text,by decide,by decide⟩
  · intro mark tail endMark
    have stop : mark.isDigit = false := by rcases endMark with rfl|rfl|rfl <;> decide
    rw [text,List.cons_append]
    rw [jsonValue.eq_2]
    exact EvidenceNumber.read_decimal true (n+1) fits mark tail stop

theorem integer_token (budget depth : Nat) (z : Int) (fits : z.natAbs < 10^19) :
    Token (jsonValue budget depth) (toString z) (integerValue z) := by
  cases z with
  | ofNat n => exact natural_token budget depth n fits
  | negSucc n => exact negative_token budget depth n fits

end NativeProof.EvidenceNumericToken
