import LoanCanonicalWitness

/-! A family with genuinely different decoded bodies. All its calls
coalesce into one run with the preceding assignments. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
open Control Steps
open Sequence.Certificates.NestedReceipt
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

def calls : Nat → Fragment
  | 0 => .skip
  | n+1 => .seq .dispatch (calls n)

def firstLength : Code → Nat
  | .seq _ (.seq (.loop _ _ (.seq (.run xs) _)) _) => xs.length
  | _ => 0

theorem grouped (n i : Nat) :
    lower (calls (n+1)) i .skip =
      .seq (.run (List.replicate (n+1) Loop.Op.dispatch)) .skip := by
  induction n generalizing i with
  | zero => rfl
  | succ n h =>
    change prepend .dispatch (lower (calls (n+1)) i .skip) = _
    rw [List.replicate_succ,h]
    rfl

theorem length (n : Nat) : firstLength (counter (calls n)) = n + 4 := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold counter
    rw [grouped]
    change (Loop.Op.step :: .copy 2 5 :: .increment 6 3 :: .copy 3 6 ::
      List.replicate (n+1) Loop.Op.dispatch).length = _
    simp

theorem distinct {n m : Nat} (different : n ≠ m) :
    counter (calls n) ≠ counter (calls m) := by
  intro same
  have h := congrArg firstLength same
  rw [length,length] at h
  exact different (Nat.add_right_cancel h)

theorem unbounded (n : Nat) :
    ∃ p k code, decode p 9 k = some code ∧ firstLength code = n + 4 ∧
      ∀ {x : Nat}, x ≤ 255 → ∀ (r : Steps.Input) (o : Nat → Choice),
        Good p 9 k (argument x r.value) (contract x r.write.value) o :=
  ⟨witness (calls n),_,_,parsed _,length n,fun fit r o => realizable _ fit r o⟩

#print axioms grouped
#print axioms distinct
#print axioms unbounded
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical
