import HostMixedShutdownGuardsWords

/-! Derive the scalar updates used by the worker and its three
    helpers. The comparison expressions are total at all submitted
    word values. Arithmetic also checks range before any write. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Raw.Full Raw.Full.Goal
variable {s : Store} {i j n k flag : Nat} {f : Func} {d e : Change}
    {rv : Schema.Rvalue} {v : Full.Value}
variable {ty : IntTy} {lhs rhs : Schema.Operand} {arg : Nat}

theorem sumWords {a b c : Int} (width : ty = .U64 ∨ ty = .Usize)
    (add : Full.arith false 64 .Add a b = .ok c) :
    Full.binary .Add (number a ty) (number b ty) = .ok (number c ty) := by
  rcases width with rfl|rfl
  · change (do return number (← Full.arith false 64 .Add a b) .U64 : X Full.Value) = _
    rw [add]
    rfl
  change (do return number (← Full.arith false 64 .Add a b) .Usize : X Full.Value) = _
  rw [add]
  rfl

theorem plus (width : ty = .U64 ∨ ty = .Usize)
    (old : readOperand s lhs = some (number n ty,s))
    (count : readOperand s rhs = some (number k ty,s))
    (bound : n+k ≤ rounds) :
    compute s (.Binary .Add lhs rhs) = .ok (number (n+k : Nat) ty,s) := by
  have fit : Full.Fits false 64 (↑(n+k : Nat)) := by
    simp only [Full.Fits,Bool.false_eq_true,if_false]
    unfold rounds at bound
    omega
  have add : Full.arith false 64 .Add n k = .ok (↑(n+k : Nat)) := by
    rw [Full.arith,Full.exact,show (n:Int) + k = ↑(n+k : Nat) by omega,if_pos fit]
  have result := sumWords width add
  rw [compute]
  simp only [old,count,must,bind,Except.bind,result]
  rfl

theorem minus (old : s.locals[5]? = some (number n .Usize))
    (count : s.locals[23]? = some (number k .Usize))
    (bound : n ≤ bytes) (valid : k ≤ n) :
    compute s (.Binary .Sub (.Copy 5) (.Copy 23)) = .ok (number (n-k : Nat) .Usize,s) := by
  have fit : Full.Fits false 64 (↑(n-k : Nat)) := by
    simp only [Full.Fits,Bool.false_eq_true,if_false]
    unfold bytes at bound
    omega
  have ar : Full.arith false 64 .Sub n k = .ok (↑(n-k : Nat)) := by
    rw [Full.arith,Full.exact,show (n:Int) - k = ↑(n-k : Nat) by omega,if_pos fit]
  have result : Full.binary .Sub (number n .Usize) (number k .Usize) =
      .ok (number (n-k : Nat) .Usize) := by
    change (do return number (← arith false 64 .Sub n k) .Usize : X Full.Value) = _
    rw [ar]
    rfl
  rw [compute]
  simp only [must,bind,Except.bind,result,
    EchoReceive.copy old (EchoReceive.numberLive ..) (EchoReceive.numberFree ..),
    EchoReceive.copy count (EchoReceive.numberLive ..) (EchoReceive.numberFree ..)]
  rfl

theorem mutate (src : s.locals[arg]? = some (number n ty))
    (ran : Calls.write f s ⟨i,[]⟩ (.Copy arg) = .ok d) :
    d.data.locals[i]? = some (number n ty) ∧ ∀ j, j ≠ i → d.data.locals[j]? = s.locals[j]? := by
  simp only [Calls.write,Option.some.injEq,bindOk,mustOk,pureOk,reqOk,
    EchoReceive.copy src (EchoReceive.numberLive ..) (EchoReceive.numberFree ..)] at ran
  obtain ⟨_,_,_,rfl,_,assigned,rfl⟩ := ran
  exact placed assigned

#print axioms sumWords
#print axioms plus
#print axioms minus
#print axioms mutate
end Makoto.S1.Raw.EchoBudget.Guards
