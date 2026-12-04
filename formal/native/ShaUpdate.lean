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

theorem span (p n i : Nat) (valid : p+n < 2^64) (live : i < n) :
    p+i < 2^64 ∧ i+1 ≤ n ∧ (n-i)-1 = n-(i+1) := by omega

end Norito.Native.ShaUpdate
