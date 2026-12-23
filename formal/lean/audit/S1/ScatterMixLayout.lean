import WideMixRun

/-! A layout associates a caller root and a checked interval with each
formal. The same root may occur in any positions. The mixed-call
adapter uses the checked endpoint slots, not the original operands. -/
namespace Makoto.S1.ScatterMix
open Forest (Roots State size)
open WideMix (stored)

def slots (dst j : Nat) := dst+2+2*j

def loan (root : Nat → Nat) (dst j : Nat) : Loans.Loan :=
  ⟨j,⟨root j,[.range (slots dst j) (slots dst j+1)]⟩,j != 0,true⟩

def plan (n : Nat) (root : Nat → Nat) (dst : Nat) : Mixed.Plan :=
  ⟨5,none,[(n,.move (dst+1))],(List.range n).map (loan root dst),[]⟩

structure Layout (n : Nat) (root : Nat → Nat) (dst : Nat) (k stop : Nat → Nat)
    (sizes : List Nat) : Prop where
  arity : 3 ≤ n
  fresh : sizes.length ≤ dst
  bound : ∀ j < n, root j < sizes.length
  room : ∀ j < n, k j < stop j ∧ stop j ≤ size sizes (root j)
  apart : ∀ i < n, ∀ j < n, i ≠ j → root i = root j → stop i ≤ k j ∨ stop j ≤ k i

def CheckedAt (dst : Nat) (s : Frame) (k stop : Nat → Nat) (upto : Nat) :=
  ∀ j < upto, Chain.Ends s (slots dst j) (k j) (stop j)

def views (root k stop : Nat → Nat) (a : Roots) : Roots :=
  fun j => Chain.part (a (root j)) (k j) (stop j)

def donor (root k : Nat → Nat) (a : Roots) := (a (root 0))[k 0]?.getD .unit

def update (root k : Nat → Nat) (x : Int) (v : Value) (j : Nat) (a : Roots) : Roots :=
  fun r => if j ≠ 0 ∧ r = root j then (a r).set (k j) (stored x v j) else a r

def effect (root k : Nat → Nat) (x : Int) (v : Value) : List Nat → Roots → Roots
  | [],a => a
  | j :: js,a => effect root k x v js (update root k x v j a)

end Makoto.S1.ScatterMix
