import SeedDraws

/-!
The unsigned HI branches choose one of three paths through the loop.
The zero-divisor branch can never be taken. The next x3 is always
the unmultiplied state of the last draw actually executed.
-/
namespace NiuePay.A64.Deferred.Capture.Generator
open NiuePay.Batch
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

variable {s : State} {base p left : Word}

theorem branch (h : Ready s base p left) :
    traverse s = if (a s).1 % 5 = 0 then
        if (c s).1 % 10 = 0 then some (discounted s) else some (charged s)
      else some (paid s) := by
  change (if kind.next 96 (firstPass s) = 37 then some (paid s) else
    (if full.next 116 (assessed s) = 124 then some (charged s)
     else if checkRate.next 117 (assessed s) = 118 then some (discounted s)
     else none)) = _
  have nonzero : (assessed s).x 6 ≠ 0 := priceLive h
  simp only [kind, full, checkRate, Branch.next, selectKind h, waiver h, if_neg nonzero,
    decide_eq_true_eq]
  simp

theorem nextState (s : State) :
    (paid s).x 3 = (c s).2 ∧ (charged s).x 3 = (c s).2 ∧
    (discounted s).x 3 = (d s).2 := ⟨rfl,rfl,rfl⟩

theorem noShortRow (h : Ready s base p left) :
    checkRate.next 117 (assessed s) = 118 ∧
    (index s).toNat < 5 ∧ 1008 + 8*(index s).toNat + 8 ≤ 1048 := by
  have bound : (index s).toNat < 5 := by
    rw [indexEq h]
    exact BitVec.lt_def.mp (BitVec.umod_lt _ (by decide : (0 : Word) < 5))
  refine ⟨?_,bound,by omega⟩
  exact if_neg (priceLive h)

#print axioms branch
#print axioms nextState
#print axioms noShortRow
end NiuePay.A64.Deferred.Capture.Generator
