import BridgeProgram

/-!
The Columns destructor saves X20 and X19 with a pre-indexed store,
then saves FP and LR at SP+16. Both exits reload the pairs in reverse
order. In the tail-call case X0 must still name the last allocation.
Only the 32 saved bytes and the untouched register bank are needed
from the intervening execution.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime.Stack
open NiuePay.Batch ColumnMemory
open DescriptorMemory (Regs)
open Bridge.Exit (loadPair)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option format.width 400

def source : Nat → Nat
  | 0 => 20
  | 1 => 19
  | 2 => 29
  | _ => 30

private def stores (x : Regs) (m : Memory) : Nat → Memory
  | 0 => m
  | n+1 => write64 (stores x m n) (offset (x 31 - 32) (8*n)) (x (source n))

def save (x : Regs) (m : Memory) := stores x m 4

def enter (x : Regs) : Regs := fun i =>
  if i = 19 then x 0 else if i = 29 then offset (x 31 - 32) 16
  else if i = 31 then x 31 - 32 else x i

theorem entered (x : Regs) :
    enter x 19 = x 0 ∧ enter x 29 = offset (x 31 - 32) 16 ∧ enter x 31 = x 31 - 32 ∧
    (∀ i, 21 ≤ i → i ≤ 28 → enter x i = x i) ∧ enter x 0 = x 0 := by
  refine ⟨rfl,rfl,rfl,?_,rfl⟩
  intro i lo hi
  rw [enter,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

def restore (y : Regs) (m : Memory) : Option Regs := do
  let fp ← read64 m (offset (y 31) 16)
  let lr ← read64 m (offset (y 31) 24)
  let a ← read64 m (offset (y 31) 0)
  let b ← read64 m (offset (y 31) 8)
  return Bridge.Exit.put (loadPair (loadPair y 29 30 fp lr) 20 19 a b) 31 (y 31 + 32)

variable {x y : Regs} {m post : Memory}

theorem position {sp : Word} (room : 32 ≤ sp.toNat) {k : Nat} (hk : k < 32) :
    (offset (sp - 32) k).toNat = sp.toNat - 32 + k := by
  have sub : (sp - 32).toNat = sp.toNat - 32 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr room)
  rw [show offset (sp - 32) k = Bytes.offset (sp - 32) k by rfl,
    Bytes.offsetExact (by omega),sub]

theorem outside (room : 32 ≤ (x 31).toNat) (m : Memory) (q : Word)
    (miss : (x 31).toNat ≤ q.toNat ∨ q.toNat < (x 31).toNat - 32) :
    save x m q = m q := by
  have preserved (n : Nat) (hn : n ≤ 4) : stores x m n q = m q := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [stores,write64,position room (by omega),if_neg (by omega)]
      exact ih (by omega)
  exact preserved 4 (by decide)

private theorem stored (room : 32 ≤ (x 31).toNat) (m : Memory)
    (i j : Nat) (hj : j < 8) (n : Nat) (hi : i < n) (hn : n ≤ 4) :
    stores x m n (offset (x 31 - 32) (8*i+j)) = some (lane (x (source i)) j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [stores,write64,position room (by omega),position room (by omega)]
    by_cases here : i = n
    · subst n
      rw [if_pos (by omega),← Nat.add_assoc ((x 31).toNat - 32) (8*i) j,Nat.add_sub_cancel_left]
    · rw [if_neg (by omega)]
      exact ih (by omega) (by omega)

theorem saved (room : 32 ≤ (x 31).toNat)
    (kept : ∀ k, k < 32 → post (offset (x 31 - 32) k) = save x m (offset (x 31 - 32) k))
    (i : Nat) (hi : i < 4) :
    read64 post (offset (x 31 - 32) (8*i)) = some (x (source i)) := by
  apply littleEndian
  intro j hj
  have join : offset (offset (x 31 - 32) (8*i)) j = offset (x 31 - 32) (8*i+j) := by
    simp [offset,BitVec.ofNat_add,BitVec.add_assoc]
  rw [join,kept _ (by omega)]
  exact stored room m i j hj 4 hi (by decide)

theorem reloaded (room : 32 ≤ (x 31).toNat) (stack : y 31 = x 31 - 32)
    (bank : ∀ i, 21 ≤ i → i ≤ 28 → y i = x i)
    (kept : ∀ k, k < 32 → post (offset (x 31 - 32) k) = save x m (offset (x 31 - 32) k)) :
    ∃ z, restore y post = some z ∧ z 0 = y 0 ∧ ∀ i, 19 ≤ i → i ≤ 31 → z i = x i := by
  have get (i : Nat) (hi : i < 4) :
      read64 post (offset (y 31) (8*i)) = some (x (source i)) := by
    rw [stack]
    exact saved room kept i hi
  have top : y 31 + 32 = x 31 := by rw [stack,BitVec.sub_add_cancel]
  rw [restore,get 2 (by decide),get 3 (by decide),get 0 (by decide),get 1 (by decide),top]
  refine ⟨_,rfl,rfl,?_⟩
  intro i lo hi
  have cases : i = 19 ∨ i = 20 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ 21 ≤ i ∧ i ≤ 28 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|h
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [Bridge.Exit.put,loadPair,beq_iff_eq,if_neg (show i ≠ 31 by omega),
      if_neg (show i ≠ 19 by omega),if_neg (show i ≠ 20 by omega),
      if_neg (show i ≠ 30 by omega),if_neg (show i ≠ 29 by omega)]
    exact bank i h.1 h.2

#print axioms entered
#print axioms position
#print axioms outside
#print axioms saved
#print axioms reloaded
end NiuePay.A64.Deferred.Capture.Projection.Lifetime.Stack
