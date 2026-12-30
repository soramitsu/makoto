import HostMixedShutdownGuardsRead
import EchoExitData

/-! Invert the actual successful local assignment. A comparison
    result is derived from the signed or unsigned slots before
    the write. The store law recovers all unaffected operands. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Raw.Full Raw.Full.Goal
variable {s : Store} {i j n k flag : Nat} {f : Func} {d e : Change}
    {rv : Schema.Rvalue} {v : Full.Value}

theorem write (ran : perform f s (.Let flag rv) = .ok d)
    (eval : compute s rv = .ok (v,s)) :
    d.data.locals[flag]? = some v ∧ ∀ i, i ≠ flag → d.data.locals[i]? = s.locals[i]? := by
  cases put : Full.assign s ⟨flag,[]⟩ v with
  | none => simp [perform,eval,put,must,bind,Except.bind] at ran
  | some out =>
    simp [perform,eval,put,must,bind,Except.bind,pure,Except.pure] at ran
    subst d
    exact Full.placed put

theorem less (left : s.locals[i]? = some (number n .Usize))
    (right : s.locals[j]? = some (number k .Usize)) :
    compute s (.Binary .Lt (.Copy i) (.Copy j)) = .ok (bit (decide (n < k)),s) := by
  have cmp : Full.binary .Lt (number n .Usize) (number k .Usize) =
      .ok (bit (decide (n < k))) := by
    change Except.ok (bit (decide ((n:Int) < k))) = _
    simp
  rw [compute,EchoReceive.copy left (EchoReceive.numberLive ..) (EchoReceive.numberFree ..)]
  simp only [must,bind,Except.bind,EchoReceive.copy right (EchoReceive.numberLive ..)
    (EchoReceive.numberFree ..),cmp]
  rfl

theorem nonzero (left : s.locals[5]? = some (number n .Usize)) :
    compute s (.Binary .Gt (.Copy 5) (.Const (.Int "0" .Usize))) =
      .ok (bit (decide (0 < n)),s) := by
  have lit : readOperand s (.Const (.Int "0" .Usize)) = some (number 0 .Usize,s) := by cbv
  have cmp : Full.binary .Gt (number n .Usize) (number 0 .Usize) =
      .ok (bit (decide (0 < n))) := by
    change Except.ok (bit (decide ((0:Int) < n))) = _
    simp
  rw [compute,EchoReceive.copy left (EchoReceive.numberLive ..) (EchoReceive.numberFree ..)]
  simp only [must,bind,Except.bind,lit,cmp]
  rfl

theorem available (left : s.locals[6]? = some (number n .U64)) :
    compute s HostLive.EchoExit.guardValue = .ok (bit (decide (n < rounds)),s) := by
  have lit : readOperand s (.Const (.Int "1000000" .U64)) = some (number 1000000 .U64,s) := by cbv
  have cmp : Full.binary .Lt (number n .U64) (number 1000000 .U64) =
      .ok (bit (decide (n < rounds))) := by
    change Except.ok (bit (decide ((n:Int) < 1000000))) = _
    by_cases low : n < 1000000
    · simp [rounds,low,show (n:Int) < 1000000 by omega]
    simp [rounds,low,show ¬ (n:Int) < 1000000 by omega]
  rw [HostLive.EchoExit.guardValue,compute,EchoReceive.copy left (EchoReceive.numberLive ..)
    (EchoReceive.numberFree ..)]
  simp only [must,bind,Except.bind,lit,cmp]
  rfl

#print axioms write
#print axioms less
#print axioms nonzero
#print axioms available
end Makoto.S1.Raw.EchoBudget.Guards
