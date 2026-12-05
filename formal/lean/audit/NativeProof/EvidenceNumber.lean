import audit.NativeProof.EvidenceRead
import Init.Data.Nat.ToString

namespace NativeProof.EvidenceNumber
open EvidenceRead

private theorem boundary (digits : Input) (c : Char) (tail acc : Input)
    (valid : ∀ d ∈ digits, Char.isDigit d = true) (stop : c.isDigit = false) :
    List.span.loop Char.isDigit (digits ++ c :: tail) acc = (acc.reverse ++ digits, c :: tail) := by
  induction digits generalizing acc with
  | nil => simp [List.span.loop, stop]
  | cons d ds ih =>
    have hd := valid d (by simp)
    have more : ∀ x ∈ ds, Char.isDigit x = true := fun x h => valid x (by simp [h])
    simp [List.span.loop,hd,ih _ more]

/-- The sign is supplied by the certificate grammar. Every allowed magnitude
up to nineteen decimal digits ends exactly at the following delimiter. -/
theorem read_decimal (negative : Bool) (n : Nat) (width : n < 10^19)
    (mark : Char) (tail : Input) (stop : mark.isDigit = false) :
    integer negative (n.repr.toList ++ mark :: tail) =
      some (.num (Lean.JsonNumber.fromInt (if negative then -(n : Int) else (n : Int))), mark :: tail) := by
  have digits : ∀ d ∈ n.repr.toList, Char.isDigit d = true := by
    rw [Nat.toList_repr]
    exact fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  have span := boundary n.repr.toList mark tail [] digits stop
  have bounded : n.repr.toList.length ≤ 19 := (Nat.length_repr_le_iff (by decide)).mpr width
  rw [Nat.toList_repr] at bounded
  rw [integer,List.span,span]
  simp [Nat.toList_repr,bounded,guard]

end NativeProof.EvidenceNumber
