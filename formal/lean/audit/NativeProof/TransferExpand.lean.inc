import TransferImage
import TransferBytesLayout

/-!
A descriptor map retains the previous bindings underneath a newer
write to the same cell. Expanding to bytes must preserve this lookup
order. Distinct live cells must be disjoint, even when they arise
from separate writes or from overlapping ranges of a single shift.
-/
namespace NativeProof.TransferExpand
open TransferImage (Heap install fetch expire)
open TransferBytes (Memory Holds write bytes place)
open Arena (Block)

def expand (h : Heap) : Memory :=
  h.foldr (fun x m => write m x.1 [x.2]) (fun _ => none)

abbrev Aligned (h : Heap) :=
  ∀ x ∈ h, ∀ y ∈ h, x.1 = y.1 ∨ x.1+24 ≤ y.1 ∨ y.1+24 ≤ x.1

variable {h : Heap} {p x : Nat} {xs : List Nat}

private theorem cons (h : Heap) (p x : Nat) :
    expand ((p,x) :: h) = write (expand h) p [x] := rfl

private theorem chunk (m : Memory) (p x : Nat) (xs : List Nat) :
    write (write m p [x]) (p+24) xs = write m p (x :: xs) := by
  have first := TransferBytes.store (h := m) (dst := p) (xs := [x]) (n := 24) rfl rfl
  have second := TransferBytes.store (h := write m p [x]) (dst := p+24)
    (xs := xs) rfl rfl
  have combined := TransferBytes.store (h := m) (dst := p) (xs := x :: xs) rfl rfl
  have known : Holds (write (write m p [x]) (p+24) xs) p (x :: xs) := by
    have eq : bytes (x :: xs) = bytes [x] ++ bytes xs := by
      simpa only [List.singleton_append] using
        (show bytes ([x] ++ xs) = bytes [x] ++ bytes xs from List.flatMap_append)
    unfold Holds
    rw [eq, TransferBytesLayout.split]
    have len : (bytes [x]).length = 24 := TransferBytes.size [x]
    rw [len]
    exact ⟨TransferBytesLayout.keep first.installed second.frame (by omega), second.installed⟩
  funext q
  by_cases valid : p ≤ q ∧ q < p + (x :: xs).length * 24
  · have bound : q-p < (bytes (x :: xs)).length := by rw [TransferBytes.size]; omega
    have same := (known _ bound).trans (combined.installed _ bound).symm
    rwa [Nat.add_sub_of_le valid.1] at same
  · rw [List.length_cons] at valid
    rw [second.frame _ (by omega), first.frame _ (by omega),
      combined.frame _ (by rw [List.length_cons]; omega)]

theorem expand_install (h : Heap) (p : Nat) (xs : List Nat) :
    expand (install h p xs) = write (expand h) p xs := by
  induction xs generalizing h p with
  | nil => exact (TransferBytes.zero (expand h) p 0).2.symm
  | cons x xs ih => rw [install, ih, cons, chunk]

private theorem cmp {p q : Nat} (different : p ≠ q) : (p == q) = false := by
  cases e : (p == q) with
  | true => exact (different (eq_of_beq e)).elim
  | false => rfl

private theorem member (got : h.lookup p = some x) : (p,x) ∈ h := by
  induction h with
  | nil => contradiction
  | cons e h ih =>
    obtain ⟨q,y⟩ := e
    by_cases same : p = q
    · subst q
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at got
      exact got ▸ List.mem_cons_self ..
    · apply List.mem_cons_of_mem
      apply ih
      simpa only [List.lookup, cmp same] using got

theorem expand_lookup (ok : Aligned h) (got : h.lookup p = some x) :
    Holds (expand h) p [x] := by
  induction h with
  | nil => contradiction
  | cons e h ih =>
    obtain ⟨q,y⟩ := e
    rw [cons]
    have written := TransferBytes.store (h := expand h) (dst := q) (xs := [y]) (n := 24) rfl rfl
    by_cases same : p = q
    · subst q
      simp [List.lookup] at got
      subst y
      exact written.installed
    · have tail : h.lookup p = some x := by simpa only [List.lookup, cmp same] using got
      have aligned : Aligned h :=
        fun a ha b hb => ok a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
      have apart := ok (p,x) (List.mem_cons_of_mem _ (member tail)) (q,y) (List.mem_cons_self ..)
      apply TransferBytesLayout.keep (ih aligned tail) written.frame
      rw [TransferBytes.size, List.length_singleton]
      exact apart.resolve_left same

theorem expand_fetch (ok : Aligned h) (got : fetch h p xs = true) :
    Holds (expand h) p xs := by
  induction xs generalizing p with
  | nil =>
    intro i hi
    simp [bytes] at hi
  | cons x xs ih =>
    rw [fetch, Bool.and_eq_true, decide_eq_true_eq] at got
    have eq : bytes (x :: xs) = bytes [x] ++ bytes xs := by
      simpa only [List.singleton_append] using
        (show bytes ([x] ++ xs) = bytes [x] ++ bytes xs from List.flatMap_append)
    unfold Holds
    rw [eq, TransferBytesLayout.split, TransferBytes.size]
    exact ⟨expand_lookup ok got.1, ih got.2⟩

-- Expiring a binding by its starting address is sound only if its
-- entire 24-byte representation is inside or outside the freed block.
abbrev Whole (h : Heap) (b : Block) :=
  ∀ d ∈ h, d.1+24 ≤ b.base ∨ b.base+b.size ≤ d.1 ∨
    b.base ≤ d.1 ∧ d.1+24 ≤ b.base+b.size

def clear (m : Memory) (b : Block) : Memory :=
  fun p => if b.base ≤ p ∧ p < b.base+b.size then none else m p

theorem expand_free {b : Block} (whole : Whole h b) :
    expand (expire h (.free b)) = clear (expand h) b := by
  induction h with
  | nil =>
    funext p
    simp [expire, expand, clear]
  | cons e h ih =>
    obtain ⟨p,x⟩ := e
    have old := ih (fun d mem => whole d (List.mem_cons_of_mem _ mem))
    have bound := whole (p,x) (List.mem_cons_self ..)
    dsimp only at bound
    rw [cons, expire, List.filter_cons]
    simp only [expire] at old
    split
    · rename_i outside
      have past : p < b.base ∨ b.base+b.size ≤ p := of_decide_eq_true outside
      rw [cons]
      rw [old]
      funext q
      simp only [write, place, TransferBytes.size, List.length_singleton, clear]
      split <;> (try split) <;> first | rfl | omega
    · rename_i inside
      have live : ¬(p < b.base ∨ b.base+b.size ≤ p) :=
        fun ok => inside (decide_eq_true ok)
      rw [old]
      funext q
      simp only [write, place, TransferBytes.size, List.length_singleton, clear]
      split <;> (try split) <;> first | rfl | omega

run_cmd do
  checkNativeProofAxioms ``expand_install
  checkNativeProofAxioms ``expand_lookup
  checkNativeProofAxioms ``expand_fetch
  checkNativeProofAxioms ``expand_free

end NativeProof.TransferExpand
