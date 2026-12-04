import audit.Norito.Crc16

/-! Control proof for the linked ARM64 prefix CRC. The checker interprets
the actual instruction words at the basic-block boundaries and discharges
each transfer on symbolic bit vectors. This module composes those transfers
at actual stride sizes and guards, including the empty scalar tail. -/
namespace Norito.Crc16.Machine
open Norito.Crc16

/-- Continue while at least one complete group remains, with no unrolling bound. -/
def groups (k : Nat) (hk : 0 < k) (step : σ → List Byte → σ)
    (acc : σ) (bytes : List Byte) : σ × List Byte :=
  if k ≤ bytes.length then
    groups k hk step (step acc (bytes.take k)) (bytes.drop k)
  else (acc, bytes)
termination_by bytes.length
decreasing_by simp; omega

/-- A group reads exactly the next k bytes, leaving a strictly shorter tail
for the following phase. Every address in each consumed group belongs to
the original input prefix. The argument is independent of the group count. -/
theorem groups_ok (k : Nat) (hk : 0 < k) (step : σ → List Byte → σ) (view : σ → Word)
    (transfer : ∀ a bs, bs.length = k → view (step a bs) = bs.foldl byteStep (view a))
    (acc : σ) (bytes : List Byte) :
    let p := groups k hk step acc bytes
    p.2.length < k ∧ p.2.foldl byteStep (view p.1) = bytes.foldl byteStep (view acc) := by
  rw [groups]
  split
  next fit =>
    obtain ⟨bound, eq⟩ := groups_ok k hk step view transfer (step acc (bytes.take k)) (bytes.drop k)
    refine ⟨bound, eq.trans ?_⟩
    rw [transfer _ _ (by simp; omega), ← List.foldl_append, List.take_append_drop]
  next miss => exact ⟨Nat.lt_of_not_ge miss, rfl⟩
termination_by bytes.length
decreasing_by simp; omega

def scalar (four one : Word → List Byte → Word) (s : Word) (bytes : List Byte) : Word :=
  let p := groups 4 (by decide) four s bytes
  (groups 1 (by decide) one p.1 p.2).1

theorem scalar_ok (four one : Word → List Byte → Word)
    (four_ok : ∀ s bs, bs.length = 4 → four s bs = bs.foldl byteStep s)
    (one_ok : ∀ s bs, bs.length = 1 → one s bs = bs.foldl byteStep s)
    (s : Word) (bytes : List Byte) :
    scalar four one s bytes = bytes.foldl byteStep s := by
  obtain ⟨_, hf⟩ := groups_ok 4 (by decide) four id four_ok s bytes
  obtain ⟨hl, ho⟩ := groups_ok 1 (by decide) one id one_ok
    (groups 4 (by decide) four s bytes).1 (groups 4 (by decide) four s bytes).2
  have empty : (groups 1 (by decide) one (groups 4 (by decide) four s bytes).1
      (groups 4 (by decide) four s bytes).2).2 = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [empty] at ho
  exact ho.trans hf

def prefixCRC (seed : List Byte → σ) (fold : σ → List Byte → σ) (reduce : σ → Word)
    (four one : Word → List Byte → Word) (bytes : List Byte) : Word :=
  if bytes.length < 64 then scalar four one 0xffff bytes else
    let p := groups 16 (by decide) fold (seed (bytes.take 16)) (bytes.drop 16)
    scalar four one (reduce p.1) p.2

/-- At length 64 the first snapshot leaves at least 16 readable bytes for the
unconditional first PMULL iteration. Subsequent loop backedges test remaining
>15, >3, or nonzero after their respective non-wrapping decrements. -/
theorem long_first (n : Nat) (h : 64 ≤ n) : 16 ≤ n ∧ 16 ≤ n-16 := by omega

theorem prefix_ok (seed : List Byte → σ) (fold : σ → List Byte → σ) (reduce : σ → Word)
    (four one : Word → List Byte → Word)
    (seed_ok : ∀ bs, bs.length = 16 → reduce (seed bs) = bs.foldl byteStep 0xffff)
    (fold_ok : ∀ s bs, bs.length = 16 → reduce (fold s bs) = bs.foldl byteStep (reduce s))
    (four_ok : ∀ s bs, bs.length = 4 → four s bs = bs.foldl byteStep s)
    (one_ok : ∀ s bs, bs.length = 1 → one s bs = bs.foldl byteStep s)
    (bytes : List Byte) : prefixCRC seed fold reduce four one bytes = bytes.foldl byteStep 0xffff := by
  unfold prefixCRC
  split
  next => exact scalar_ok four one four_ok one_ok _ _
  next long =>
    rw [scalar_ok four one four_ok one_ok]
    obtain ⟨_, output⟩ := groups_ok 16 (by decide) fold reduce fold_ok
      (seed (bytes.take 16)) (bytes.drop 16)
    rw [output, seed_ok _ (by simp; omega), ← List.foldl_append, List.take_append_drop]

end Norito.Crc16.Machine
