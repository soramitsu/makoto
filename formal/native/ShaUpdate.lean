import Std

namespace Norito.Native.ShaUpdate

structure Acc (state byte : Type) where
  hash : state
  block : Nat → byte
  used : Nat

def step (width : Nat) (compress : state → (Nat → byte) → state)
    (s : Acc state byte) (b : byte) : Acc state byte :=
  let buffer := fun i => if i = s.used then b else s.block i
  if s.used+1 = width then ⟨compress s.hash buffer,buffer,0⟩
  else ⟨s.hash,buffer,s.used+1⟩

-- The ARM loop uses the current source pointer and a remaining-byte countdown.
-- Core uses an increasing source index. The block and digest are arbitrary.
def native (width : Nat) (compress : state → (Nat → byte) → state)
    (data : Nat → byte) (ptr : Nat) (s : Acc state byte) : Nat → Acc state byte
  | 0 => s
  | n+1 => native width compress data (ptr+1) (step width compress s (data ptr)) n

theorem loop (width : Nat) (compress : state → (Nat → byte) → state)
    (data : Nat → byte) (p n : Nat) (s : Acc state byte) :
    native width compress data p s n =
      (List.range' p n).foldl (fun t i => step width compress t (data i)) s := by
  induction n generalizing p s with
  | zero => rfl
  | succ n ih => simp [native, List.range'_succ, ih]

theorem bounded_store (positive : 0 < width) (bounded : s.used < width)
    (compress : state → (Nat → byte) → state) (b : byte) :
    (step width compress s b).used < width := by
  unfold step; split <;> simp_all <;> omega

-- The release AArch64 store uses (used AND (width - 1)) as its byte offset.
def maskedStep (k : Nat) (compress : state → (Nat → byte) → state)
    (s : Acc state byte) (b : byte) : Acc state byte :=
  let buffer := fun i => if i = (s.used &&& (2^k - 1)) then b else s.block i
  if s.used+1 = 2^k then ⟨compress s.hash buffer,buffer,0⟩
  else ⟨s.hash,buffer,s.used+1⟩

def maskedNative (k : Nat) (compress : state → (Nat → byte) → state)
    (data : Nat → byte) (ptr : Nat) (s : Acc state byte) : Nat → Acc state byte
  | 0 => s
  | n+1 => maskedNative k compress data (ptr+1) (maskedStep k compress s (data ptr)) n

theorem masked_loop (k : Nat) (compress : state → (Nat → byte) → state)
    (input : Nat → byte) (p n : Nat) (s : Acc state byte) (bound : s.used < 2^k) :
    maskedNative k compress input p s n =
      (List.range' p n).foldl (fun t i => step (2^k) compress t (input i)) s := by
  induction n generalizing p s with
  | zero => rfl
  | succ n ih =>
    simp only [maskedNative, List.range'_succ, List.foldl_cons]
    have same : maskedStep k compress s (input p) = step (2^k) compress s (input p) := by
      simp [maskedStep, step, Nat.and_two_pow_sub_one_of_lt_two_pow bound]
    rw [same]
    exact ih _ _ (bounded_store (Nat.two_pow_pos k) bound _ _)

theorem span (p n i : Nat) (valid : p+n < 2^64) (live : i < n) :
    p+i < 2^64 ∧ i+1 ≤ n ∧ (n-i)-1 = n-(i+1) := by omega

-- ADDS sets C on unsigned overflow. The source increments the high limb when
-- the wrapped low limb compares below its previous value.
theorem carryFlag (low n : BitVec 64) :
    (low+n).toNat < low.toNat ↔ 2^64 ≤ low.toNat + n.toNat := by
  rw [BitVec.toNat_add]
  have h₁ := low.isLt
  have h₂ := n.isLt
  by_cases h : low.toNat + n.toNat < 2^64
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

def updatePrefix (extent n : Nat) (compress : state → (Nat → byte) → state)
    (data : Nat → byte) (s : Acc state byte) : Bool × Acc state byte :=
  if n ≤ extent then (true, maskedNative 7 compress data 0 s n) else (false, s)

theorem prefixResult (extent n : Nat) (compress : state → (Nat → byte) → state)
    (data : Nat → byte) (s : Acc state byte) (used : s.used < 128) :
    updatePrefix extent n compress data s =
      if n ≤ extent then (true, (List.range' 0 n).foldl (fun t i => step 128 compress t (data i)) s)
      else (false,s) := by
  unfold updatePrefix
  split <;> simp_all [masked_loop]

theorem prefixAccess (n extent i : Nat) (accepted : n ≤ extent) (read : i < n) :
    i < extent := by omega

end Norito.Native.ShaUpdate
