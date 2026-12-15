import SeedFields
import SeedPaths

/-!
A whole dispatch, including the rare fourth draw. Match the original
receipt, not just its projection to the eight live columns.
-/
namespace NiuePay.A64.Deferred.Capture.Generator
open NiuePay.Batch
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

def target (s : State) : Receipt × Word :=
  if (a s).1 % 5 = 0 then
    let v := rate (b s).1
    if (c s).1 % 10 = 0 then (monthRow v ((d s).1 % v), (d s).2)
    else (monthRow v v, (c s).2)
  else
    let n := 1 + (b s).1 % 3
    let f := if (c s).1 % 3 = 0 then 0 else n * 10
    (feeRow n f, (c s).2)

theorem specification (s : State) : target s = Retail.receipt (s.x 3) := by rfl

attribute [local irreducible] paid charged discounted feeRow monthRow
  traverse a b c d quantity amount price net rate

theorem iteration {s : State} {base p left : Word} (h : Ready s base p left) :
    ∃ t, traverse s = some t ∧ Ready t base p left ∧
      t.x 3 = (Retail.receipt (s.x 3)).2 ∧
      Matches t (Retail.receipt (s.x 3)).1 (unused t) := by
  rw [← specification, branch h]
  obtain ⟨paidReady, fullReady, waiverReady⟩ := kept h
  obtain ⟨payState, fullState, waiverState⟩ := nextState s
  by_cases fee : (a s).1 % 5 = 0
  · by_cases waived : (c s).1 % 10 = 0
    · have fields := waiverFields h
      rw [netEq h, priceEq h] at fields
      simp only [target, if_pos fee, if_pos waived]
      exact ⟨_,rfl,waiverReady,waiverState,fields⟩
    · have fields := fullFields h
      rw [priceEq h] at fields
      simp only [target, if_pos fee, if_neg waived]
      exact ⟨_,rfl,fullReady,fullState,fields⟩
  · have fields := feeFields h
    rw [quantityEq h, amountEq h] at fields
    simp only [target, if_neg fee]
    exact ⟨_,rfl,paidReady,payState,fields⟩

#print axioms specification
#print axioms iteration
end NiuePay.A64.Deferred.Capture.Generator
