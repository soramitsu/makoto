import audit.NativeProof.EvidenceWire
import Init.Data.String.Lemmas.Intercalate

namespace NativeProof.EvidenceLimits
open EvidenceWire

private theorem joined_count (xs : List String) :
    xs.length ≤ (",".intercalate xs).length + 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [String.intercalate_cons_cons]
      simp only [String.length_append,List.length_cons] at *
      change ys.length + 1 + 1 ≤ x.length + 1 + (",".intercalate (y::ys)).length + 1
      omega

private theorem joined_element (xs : List String) (x : String) (h : x ∈ xs) :
    x.length ≤ (",".intercalate xs).length := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => simpa using List.mem_singleton.mp h ▸ Nat.le_refl a.length
    | cons b bs =>
      rw [String.intercalate_cons_cons,String.length_append,String.length_append]
      rcases List.mem_cons.mp h with same | later
      · subst x; omega
      · have := ih later; omega

theorem array_count (xs : List String) : xs.length ≤ (array xs).length := by
  have h := joined_count xs
  simp only [array,String.length_append]
  change xs.length ≤ 1 + (",".intercalate xs).length + 1
  omega

theorem object_count (xs : List String) : xs.length ≤ (obj xs).length := by
  have h := joined_count xs
  simp only [obj,String.length_append]
  change xs.length ≤ 1 + (",".intercalate xs).length + 1
  omega

theorem array_element (xs : List String) (x : String) (h : x ∈ xs) : x.length ≤ (array xs).length := by
  have bound := joined_element xs x h
  simp only [array,String.length_append]
  omega

theorem object_element (xs : List String) (x : String) (h : x ∈ xs) : x.length ≤ (obj xs).length := by
  have bound := joined_element xs x h
  simp only [obj,String.length_append]
  omega

theorem member_value (k v : String) : v.length ≤ (member k v).length := by
  simp only [member,String.length_append]
  omega

end NativeProof.EvidenceLimits
