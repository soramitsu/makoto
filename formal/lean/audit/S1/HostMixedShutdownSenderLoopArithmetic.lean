import HostMixedShutdownSenderLoopRules

/-! A successful conversion and addition use the actual positive
    host result. No premise about an upper bound on this result is
    required to infer strict progress. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.SendLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g f : Func} {x y z : Tag}
    {s t : Store} {m u : Mem} {a : Advice} {b : Budget}
    {k : StmtKind} {i j n len : Nat} {sp : Span} {d e : Full.Change}
    {h r : Watch} {c v : Config Block} {xs ys body : Raw.Block}
    {tail : Spine Block} {l : Loop}


open EchoReceive (copy numberLive)
variable {status : Int} {part : Nat}

theorem statusFlag (here : s.locals[8]? = some (number status .I64)) :
    compute s (.Binary .Le (.Copy 8) (.Const (.Int "0" .I64))) =
      .ok (bit (decide (status ≤ 0)),s) := by
  have c : readOperand s (.Const (.Int "0" .I64)) = some (number 0 .I64,s) := by cbv
  have val : Full.binary .Le (number status .I64) (number 0 .I64) =
      .ok (bit (decide (status ≤ 0))) := rfl
  rw [compute,copy here (numberLive ..) (EchoReceive.numberFree ..)]
  simp only [must,bind,Except.bind,c,val]
  rfl

theorem cast (here : s.locals[8]? = some (number status .I64))
    (positive : 0 < status) (hit : perform f s amount = .ok d) :
    d.data.locals[12]? = some (number status.toNat .Usize) := by
  have read := copy here (numberLive ..) (EchoReceive.numberFree ..)
  cases converted : Full.convert false (Data.signed .Usize) (Data.bits .Usize) status with
  | error err => simp [amount,perform,compute,read,must,number,converted,bind,Except.bind] at hit
  | ok value =>
    have eq : value = status := by
      simp [Full.convert,Full.exact] at converted
      split at converted <;> cases converted
      rfl
    subst value
    apply (Guards.write (flag := 12) (rv := .Cast (.Copy 8) .Usize false) hit ?_).1
    rw [compute,read,Int.toNat_of_nonneg (by omega : 0 ≤ status)]
    simp [must,number,bind,Except.bind,converted,pure,Except.pure]

theorem addRule (x y : Int) :
    Full.binary .Add (number x .Usize) (number y .Usize) =
      (do return number (← Full.arith false 64 .Add x y) .Usize : X Full.Value) := by
  change (do return number (← Full.arith false 64 .Add x y) .Usize : X Full.Value) = _
  rfl

theorem total {lhs rhs : Int}
    (old : s.locals[4]? = some (number lhs .Usize))
    (fresh : s.locals[12]? = some (number rhs .Usize))
    (hit : perform f s add = .ok d) :
    d.data.locals[13]? = some (number (lhs+rhs) .Usize) := by
  have a := copy old (numberLive ..) (EchoReceive.numberFree ..)
  have b := copy fresh (numberLive ..) (EchoReceive.numberFree ..)
  cases sum : Full.arith false 64 .Add lhs rhs with
  | error err =>
    have bad : Full.binary .Add (number lhs .Usize) (number rhs .Usize) = .error err := by
      rw [addRule,sum]
      rfl
    rw [add,perform,compute,a] at hit
    simp only [must,bind,Except.bind,b,bad] at hit
    contradiction
  | ok value =>
    have calcOK := sumWords (ty := .Usize) (.inr rfl) sum
    have eq : value = lhs + rhs := by
      rw [Full.arith,Full.exact] at sum
      split at sum <;> cases sum
      rfl
    subst value
    apply (Guards.write (flag := 13) (rv := .Binary .Add (.Copy 4) (.Copy 12)) hit ?_).1
    rw [compute,a]
    simp only [must,bind,Except.bind,b,calcOK]
    rfl

theorem increased (old : s.locals[4]? = some (number n .Usize))
    (fresh : s.locals[12]? = some (number part .Usize))
    (hit : perform f s add = .ok d) :
    d.data.locals[13]? = some (number (n+part : Nat) .Usize) := by
  rw [Int.natCast_add]
  exact total old fresh hit

#print axioms statusFlag
#print axioms cast
#print axioms addRule
#print axioms total
#print axioms increased
end Makoto.S1.Raw.EchoBudget.Guards.SendLoop
