import SeedPass
import SeedMemory

/-!
Run the linked countdown until the exit branch. Exhausting fuel,
entering the dead zero-divisor path or taking a wrong transfer fails
closed. The next traversal sees the registers and scratch left by the
preceding one. The proof constructs the unused payloads afterwards.
-/
namespace NiuePay.A64.Deferred.Capture.Generator
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
attribute [local irreducible] traverse advance Retail.generate Retail.receipt

def walk : Nat → State → Memory → Option (State × Memory)
  | 0, _, _ => none
  | fuel+1, s, m => do
    let t ← traverse s
    let next := advance t
    let written := commit m (t.x 10-122) (cell t)
    if finish.next 89 next = 133 then some (next, written)
    else if finish.next 89 next = 90 then walk fuel next written
    else none

def finalSeed : Nat → Word → Word
  | 0, x => x
  | n+1, x => finalSeed n (Retail.receipt x).2

variable {s : State} {base p : Word}

private theorem nextCount (n : Nat) :
    BitVec.ofNat 64 (n+1) - 1 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ (1 : Word)

theorem one (n : Nat) (h : Ready s base p (BitVec.ofNat 64 (n+1))) (small : n < 2^64) :
    ∃ t, traverse s = some t ∧ t.x 10-122 = p ∧
      Ready (advance t) base (p+160) (BitVec.ofNat 64 n) ∧
      (advance t).x 3 = (Retail.receipt (s.x 3)).2 ∧
      (∀ i, i < 154 → cell t i = Encoding.field (Retail.receipt (s.x 3)).1 (unused t) i) ∧
      finish.next 89 (advance t) = (if n = 0 then 133 else 90) := by
  obtain ⟨t, hit, ready, seed, fields⟩ := iteration h
  obtain ⟨step, same⟩ := advanced ready
  rw [nextCount] at step
  refine ⟨t, hit, ?_, step, same.trans seed, stored fields, ?_⟩
  · rw [ready.cursor, BitVec.add_sub_cancel]
  · have zero : BitVec.ofNat 64 n = (0 : Word) ↔ n = 0 := by
      rw [BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
      rfl
    rw [(transfers _).2.2.2.2, step.count]
    simp only [zero]

private theorem shifted (p : Word) (n : Nat) :
    offset (p+160) (n*160) = offset p ((n+1)*160) := by
  rw [offset, offset, Nat.succ_mul, Nat.add_comm (n*160), BitVec.ofNat_add, BitVec.add_assoc]
  rfl

def Complete (n : Nat) (base p : Word) (s : State) (m : Memory) : Prop :=
  ∃ out fill,
    walk n s m = some (out, Encoding.write m p (Retail.generate n (s.x 3)) fill) ∧
    Ready out base (offset p (n*160)) 0 ∧ out.x 3 = finalSeed n (s.x 3)

private theorem lastRow (h : Ready s base p 1) (fits : p.toNat + 160 < 2^64) (m : Memory) :
    Complete 1 base p s m := by
  obtain ⟨t, hit, pos, step, seed, fields, exit⟩ := one 0 h (by decide)
  refine ⟨advance t, fun _ => unused t, ?_, step, seed⟩
  have same := commitCons (m := m) (p := p) (rs := []) (by simpa using fits)
    fields (fun _ => unused t)
  rw [commitNil] at same
  rw [walk, hit, Retail.generate, Retail.generate]
  simp only [Option.bind_eq_bind, Option.bind_some, pos, exit, if_true]
  have moreEq : more (unused t) (fun _ => unused t) = fun _ => unused t := by
    funext k; cases k <;> rfl
  rw [moreEq] at same
  rw [same]

private theorem nextRow (n : Nat) (h : Ready s base p (BitVec.ofNat 64 (n+1+1)))
    (fits : p.toNat + (n+1+1)*160 < 2^64) (m : Memory)
    (ih : ∀ {s : State} {p : Word}, Ready s base p (BitVec.ofNat 64 (n+1)) →
      p.toNat + (n+1)*160 < 2^64 → ∀ m, Complete (n+1) base p s m) :
    Complete (n+1+1) base p s m := by
  obtain ⟨t, hit, pos, step, seed, fields, exit⟩ := one (n+1) h (by omega)
  have room : (p+160).toNat = p.toNat + 160 :=
    position (addr := p) (k := 160) (by omega)
  obtain ⟨out, fill, ran, last, final⟩ := ih step (by omega) (commit m p (cell t))
  rw [seed] at ran final
  rw [shifted] at last
  refine ⟨out, more (unused t) fill, ?_, last, final⟩
  have fit : p.toNat + ((Retail.receipt (s.x 3)).1 ::
      Retail.generate (n+1) (Retail.receipt (s.x 3)).2).length*160 < 2^64 := by
    rw [List.length_cons, Retail.count]
    exact fits
  rw [walk, hit, Retail.generate]
  simp only [Option.bind_eq_bind, Option.bind_some, pos, exit, Nat.succ_ne_zero,
    if_false, show (90 : Nat) ≠ 133 by decide, if_true]
  rw [ran, commitCons fit fields fill]

theorem generated (n : Nat) (h : Ready s base p (BitVec.ofNat 64 (n+1)))
    (fits : p.toNat + (n+1)*160 < 2^64) (m : Memory) :
    Complete (n+1) base p s m := by
  induction n generalizing s p m with
  | zero => exact lastRow h fits m
  | succ n ih => exact nextRow n h fits m ih

#print axioms one
#print axioms generated
end NiuePay.A64.Deferred.Capture.Generator
