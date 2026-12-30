import HostMixedShutdownBudgetReplay

/-! A fresh invocation has no previous guard sample. Later
    samples refer to the actual values of the loop variables
    at the previous body entry, including unchanged send and
    shift limits. A failed write or early break needs no repeat. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

inductive Sample where
  | receive (rounds : Nat)
  | drain (used : Nat)
  | send (sent total : Nat)
  | shift (index count : Nat)
  | frame (index : Nat)
  deriving BEq, DecidableEq

inductive Previous where
  | fresh (fid site : Nat)
  | seen (value : Sample)
  deriving BEq, DecidableEq

def Sample.take : Sample → Bool
  | .receive n => decide (n < rounds)
  | .drain u => decide (0 < u)
  | .send n k | .shift n k => decide (n < k)
  | .frame n => decide (n < bytes)

def Sample.left : Sample → Nat
  | .receive n => rounds - n
  | .drain u => u
  | .send n k | .shift n k => k - n
  | .frame n => bytes - n

def Previous.remaining : Previous → Nat
  | .fresh fid site => (limit fid site).getD 0
  | .seen sample => sample.left - 1

def Previous.next : Previous → Sample → Bool
  | .fresh 7 3,.receive n => n == 0
  | .fresh 7 22,.drain u => decide (u ≤ bytes)
  | .fresh 5 1,.send n k | .fresh 6 4,.shift n k => n == 0 && decide (k ≤ bytes)
  | .fresh 20 1,.frame n => n == 0
  | .seen (.receive n),.receive k => k == n+1
  | .seen (.drain u),.drain v => decide (v < u)
  | .seen (.send n k),.send i h => h == k && decide (n < i)
  | .seen (.shift n k),.shift i h => h == k && i == n+1
  | .seen (.frame n),.frame i => i == n+1
  | _,_ => false

variable {r : Previous} {x : Sample}

theorem Sample.positive (yes : x.take = true) : 0 < x.left := by
  cases x <;> simp only [take,left,decide_eq_true_eq] at * <;> omega

theorem Previous.decreases (step : r.next x = true) : x.left ≤ r.remaining := by
  unfold next at step
  split at step <;> simp only [remaining,Sample.left,limit,Option.getD_some,
    beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq] at * <;> first | omega | contradiction

theorem Previous.allowed {n : Nat}
    (bound : r.remaining ≤ n) (step : r.next x = true) (taken : x.take = true) :
    0 < n ∧ (Previous.seen x).remaining ≤ n-1 := by
  have le := Nat.le_trans (Previous.decreases step) bound
  have low := Sample.positive taken
  rw [Previous.remaining]
  omega

#print axioms Sample.positive
#print axioms Previous.decreases
#print axioms Previous.allowed
end Makoto.S1.Raw.EchoBudget.Guards
