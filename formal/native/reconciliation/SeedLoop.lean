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

def driveWith (step : State → Option State) : Nat → State → Memory → Option (State × Memory)
  | 0, _, _ => none
  | fuel+1, s, m => do
    let t ← step s
    let next := advance t
    let written := commit m (t.x 10-122) (cell t)
    if finish.next 89 next = 133 then some (next, written)
    else if finish.next 89 next = 90 then driveWith step fuel next written
    else none

def walk := driveWith traverse

private def iterateState (next : Word → Word) : Nat → Word → Word
  | 0, x => x
  | n+1, x => iterateState next n (next x)

def finalSeed := iterateState (fun x => (Retail.receipt x).2)

private theorem succSeed (next : Word → Word) (n : Nat) (x : Word) :
    iterateState next (n+1) x = iterateState next n (next x) := by
  rw [iterateState]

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

-- Work with an arbitrary traversal in the loop law. This keeps the
-- kernel from evaluating a symbolic generator while checking induction.
abbrev Run := Nat → State → Memory → Option (State × Memory)

def PassLaw (go : Run) (rows : Nat → Word → List Receipt) (last : Nat → Word → Word) :=
  ∀ n : Nat, ∀ {s : State} {base p : Word},
    Ready s base p (BitVec.ofNat 64 (n+1)) → n < 2^64 →
    ∃ (t : State) (r : Receipt) (f : Nat → Byte) (u : Encoding.Unused), Ready t base (p+160) (BitVec.ofNat 64 n) ∧
      rows (n+1) (s.x 3) = r :: rows n (t.x 3) ∧
      last (n+1) (s.x 3) = last n (t.x 3) ∧
      (∀ i, i < 154 → f i = Encoding.field r u i) ∧
      ∀ m, go (n+1) s m = if n = 0 then some (t, commit m p f)
        else go n t (commit m p f)

theorem runEq (step : State → Option State) (n : Nat) {s t : State}
    (hit : step s = some t) (pos : t.x 10-122 = p)
    (exit : finish.next 89 (advance t) = (if n = 0 then 133 else 90)) (m : Memory) :
    driveWith step (n+1) s m = if n = 0 then some (advance t, commit m p (cell t))
      else driveWith step n (advance t) (commit m p (cell t)) := by
  rw [driveWith, hit]
  by_cases done : n = 0 <;>
    simp only [Option.bind_eq_bind, Option.bind_some, pos, exit, done, if_true,
      if_false, show (90 : Nat) ≠ 133 by decide]

theorem law : PassLaw walk Retail.generate finalSeed := by
  intro n s base p h small
  obtain ⟨t,hit,pos,step,seed,fields,exit⟩ := one n h small
  refine ⟨advance t,(Retail.receipt (s.x 3)).1,cell t,unused t,step,?_,?_,fields,
    runEq traverse n hit pos exit⟩
  · rw [seed, Retail.generate]
  · rw [seed]
    exact succSeed (fun x => (Retail.receipt x).2) n (s.x 3)

private theorem compose {go : Run} {rows : Nat → Word → List Receipt} {last : Nat → Word → Word}
    (pass : PassLaw go rows last)
    (count : ∀ n x, (rows n x).length = n)
    (empty : ∀ x, rows 0 x = []) (nilSeed : ∀ x, last 0 x = x)
    (n : Nat) (h : Ready s base p (BitVec.ofNat 64 (n+1)))
    (fits : p.toNat + (n+1)*160 < 2^64) (m : Memory) :
    ∃ out fill, go (n+1) s m = some (out, Encoding.write m p (rows (n+1) (s.x 3)) fill) ∧
      Ready out base (offset p ((n+1)*160)) 0 ∧ out.x 3 = last (n+1) (s.x 3) := by
  induction n generalizing s p m with
  | zero =>
    obtain ⟨t,r,f,u,ready,seq,seed,fields,step⟩ := pass 0 h (by decide)
    refine ⟨t, more u (fun _ => u), ?_, ready, ?_⟩
    · have fit : p.toNat + (r :: rows 0 (t.x 3)).length*160 < 2^64 := by
        rw [List.length_cons,count]; exact fits
      rw [step, if_pos rfl, seq, ← commitCons fit fields, empty, commitNil]
    · rw [seed,nilSeed]
  | succ n ih =>
    obtain ⟨t,r,f,u,ready,seq,seed,fields,step⟩ := pass (n+1) h (by omega)
    have room : (p+160).toNat = p.toNat + 160 :=
      position (addr := p) (k := 160) (by omega)
    obtain ⟨out,fill,ran,kept,final⟩ := ih ready (by omega) (commit m p f)
    rw [shifted] at kept
    have fit : p.toNat + (r :: rows (n+1) (t.x 3)).length*160 < 2^64 := by
      rw [List.length_cons,count]; exact fits
    refine ⟨out,more u fill,?_,kept,final.trans seed.symm⟩
    rw [step, if_neg (Nat.succ_ne_zero _), seq, ← commitCons fit fields, ran]

theorem generated (n : Nat) (h : Ready s base p (BitVec.ofNat 64 (n+1)))
    (fits : p.toNat + (n+1)*160 < 2^64) (m : Memory) :
    Complete (n+1) base p s m :=
  compose law Retail.count (fun x => by rw [Retail.generate]) (fun _ => rfl) n h fits m

#print axioms one
#print axioms law
#print axioms generated
end NiuePay.A64.Deferred.Capture.Generator
