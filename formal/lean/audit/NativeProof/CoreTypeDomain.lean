import audit.NativeProof.ScopedWordCore
import Makoto.Proof.Seq

namespace NativeProof.CoreTypeDomain
open Makoto.Seq

/-- The quantifier emitted for a sequence ranges over exactly its stored
elements, including the empty list. Out-of-range defaults never enter the domain. -/
theorem sequence [Inhabited α] (xs : List α) (p : α → Prop) :
    (∀ i : Int, 0 ≤ i → i < len xs → p (get xs i)) ↔ ∀ x ∈ xs, p x := by
  constructor
  · intro all x member
    obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp member
    have endBound : (i : Int) < len xs := by unfold len; exact_mod_cast h
    have rooted := all i (by omega) endBound
    rw [get_eq_getElem xs (by omega) endBound] at rooted
    simpa using rooted
  · intro all i lower upper
    rw [get_eq_getElem xs lower upper]
    exact all _ (List.getElem_mem _)

theorem fixed_array [Inhabited α] (xs : List α) (n : Nat) (p : α → Prop) :
    (len xs = n ∧ ∀ i : Int, 0 ≤ i → i < (n : Int) → p (get xs i)) ↔
      xs.length = n ∧ ∀ x ∈ xs, p x := by
  constructor
  · rintro ⟨size,values⟩
    exact ⟨by change (xs.length : Int) = _ at size; exact_mod_cast size, (sequence xs p).mp (by simpa [size] using values)⟩
  · rintro ⟨size,values⟩
    have measured : len xs = n := by unfold len; exact_mod_cast size
    exact ⟨measured,by simpa [measured] using (sequence xs p).mpr values⟩

theorem slice [Inhabited α] (xs : List α) (limit : Nat) (p : α → Prop) :
    (0 ≤ len xs ∧ len xs ≤ limit ∧ ∀ i : Int, 0 ≤ i → i < len xs → p (get xs i)) ↔
      xs.length ≤ limit ∧ ∀ x ∈ xs, p x := by
  rw [sequence xs p]
  simp [len]

theorem option (v : Option α) (p : α → Prop) :
    (∀ x, v = some x → p x) ↔ (match v with | some x => p x | none => True) := by
  cases v <;> simp

theorem unsigned (w : Nat) (n : Int) :
    (0 ≤ n ∧ n ≤ (2^w : Nat) - (1 : Int)) ↔ ∃ x : BitVec w, (x.toNat : Int) = n := by
  constructor
  · rintro ⟨lo,hi⟩
    have bound : n.toNat < 2^w := by omega
    exact ⟨⟨n.toNat,bound⟩,Int.toNat_of_nonneg lo⟩
  · rintro ⟨x,rfl⟩
    have bound := x.isLt
    omega

theorem signed (w : Nat) (positive : 0 < w) (n : Int) :
    (-(2^(w-1) : Int) ≤ n ∧ n ≤ (2^(w-1) : Int)-1) ↔ ∃ x : BitVec w, x.toInt = n := by
  constructor
  · rintro ⟨lo,hi⟩
    exact ⟨BitVec.ofInt w n,BitVec.toInt_ofInt_eq_self positive lo (by omega)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.le_toInt,by have h := x.toInt_lt; omega⟩

/-- An arbitrary typed byte buffer satisfies the precise implicit type
hypothesis checked at the signed word and quotient recursion sites. -/
theorem bytes (xs : List (BitVec 8)) :
    ScopedWordCore.bytesOK (xs.map (fun x => (x.toNat : Int))) := by
  unfold ScopedWordCore.bytesOK
  apply (sequence _ (fun n : Int => 0 ≤ n ∧ n ≤ 255)).mpr
  intro n member
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp member
  exact (unsigned 8 _).mpr ⟨x,rfl⟩

end NativeProof.CoreTypeDomain
