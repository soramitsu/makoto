import HostMixedShutdownGuardsArithmetic
import HostMixedShutdownGuardsCompare

/-! The five repeat transitions come from different assignments.
    A complete frame shortens the live buffer, a positive short
    write advances the sent count, and the other three add one. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Raw.Full Raw.Full.Goal
variable {s : Store} {i j n k flag : Nat} {f : Func} {d e : Change}
    {rv : Schema.Rvalue} {v : Full.Value}
variable {t : Change}
open EchoReceive (copy numberLive )

theorem receiveStep (old : s.locals[6]? = some (number n .U64)) (room : n < rounds)
    (inc : perform f s (.Let 8 (.Binary .Add (.Copy 6) (.Const (.Int "1" .U64)))) = .ok d)
    (set : Calls.write f d.data ⟨6,[]⟩ (.Copy 8) = .ok e) :
    e.data.locals[6]? = some (number (n+1 : Nat) .U64) ∧
      (Previous.seen (.receive n)).next (.receive (n+1)) = true := by
  have one : readOperand s (.Const (.Int "1" .U64)) = some (number (1:Nat) .U64,s) := by cbv
  have evaluateSum := plus (.inl rfl) (copy old (numberLive ..) (EchoReceive.numberFree ..)) one room
  exact ⟨(mutate (write inc evaluateSum).1 set).1,by simp [Previous.next]⟩

theorem drainStep (used : s.locals[5]? = some (number n .Usize))
    (frame : s.locals[23]? = some (number k .Usize))
    (bound : n ≤ bytes) (written : 0 < k) (fits : k ≤ n)
    (sub : perform f s (.Let 32 (.Binary .Sub (.Copy 5) (.Copy 23))) = .ok d)
    (set : Calls.write f d.data ⟨5,[]⟩ (.Copy 32) = .ok e) :
    e.data.locals[5]? = some (number (n-k : Nat) .Usize) ∧
      (Previous.seen (.drain n)).next (.drain (n-k)) = true := by
  refine ⟨(mutate (write sub (minus used frame bound fits)).1 set).1,?_⟩
  simp only [Previous.next,decide_eq_true_eq]
  omega

theorem sendStep (sent : s.locals[4]? = some (number n .Usize))
    (endAt : s.locals[2]? = some (number j .Usize))
    (part : s.locals[12]? = some (number k .Usize))
    (bound : j ≤ bytes) (positive : 0 < k) (fits : n+k ≤ j)
    (inc : perform f s (.Let 13 (.Binary .Add (.Copy 4) (.Copy 12))) = .ok d)
    (set : Calls.write f d.data ⟨4,[]⟩ (.Copy 13) = .ok e) :
    e.data.locals[4]? = some (number (n+k : Nat) .Usize) ∧
    e.data.locals[2]? = some (number j .Usize) ∧
      (Previous.seen (.send n j)).next (.send (n+k) j) = true := by
  have wide : n+k ≤ rounds := by unfold bytes at bound;unfold rounds;omega
  have evaluateSum := plus (.inr rfl) (copy sent (numberLive ..) (EchoReceive.numberFree ..))
    (copy part (numberLive ..) (EchoReceive.numberFree ..)) wide
  obtain ⟨new,old⟩ := write inc evaluateSum
  obtain ⟨atSlot,kept⟩ := mutate new set
  refine ⟨atSlot,(kept 2 (by decide)).trans ((old 2 (by decide)).trans endAt),?_⟩
  simp [Previous.next,positive]

theorem shiftStep (index : s.locals[6]? = some (number n .Usize))
    (count : s.locals[5]? = some (number k .Usize)) (bound : k ≤ bytes) (inside : n < k)
    (inc : perform f s (.Let 9 (.Binary .Add (.Copy 6) (.Const (.Int "1" .Usize)))) = .ok d)
    (set : Calls.write f d.data ⟨6,[]⟩ (.Copy 9) = .ok e) :
    e.data.locals[6]? = some (number (n+1 : Nat) .Usize) ∧
    e.data.locals[5]? = some (number k .Usize) ∧
      (Previous.seen (.shift n k)).next (.shift (n+1) k) = true := by
  have wide : n+1 ≤ rounds := by unfold bytes at bound;unfold rounds;omega
  have one : readOperand s (.Const (.Int "1" .Usize)) = some (number (1:Nat) .Usize,s) := by cbv
  have evaluateSum := plus (.inr rfl) (copy index (numberLive ..) (EchoReceive.numberFree ..)) one wide
  obtain ⟨new,old⟩ := write inc evaluateSum
  obtain ⟨atSlot,kept⟩ := mutate new set
  exact ⟨atSlot,(kept 5 (by decide)).trans ((old 5 (by decide)).trans count),by simp [Previous.next]⟩

theorem frameStep (index : s.locals[2]? = some (number n .Usize))
    (cap : s.locals[1]? = some (number bytes .Usize)) (inside : n < bytes)
    (loadAt : perform f s (.Let 11 (.Load ⟨2,[]⟩)) = .ok t)
    (inc : perform f t.data (.Let 12 (.Binary .Add (.Copy 11) (.Const (.Int "1" .Usize)))) = .ok d)
    (set : Calls.write f d.data ⟨2,[]⟩ (.Copy 12) = .ok e) :
    e.data.locals[2]? = some (number (n+1 : Nat) .Usize) ∧
    e.data.locals[1]? = some (number bytes .Usize) ∧
      (Previous.seen (.frame n)).next (.frame (n+1)) = true := by
  have read : Full.load s ⟨2,[]⟩ = some (number n .Usize) := by
    simp [Full.load,Full.locate,index,resolve,Full.get,numberLive,guard]
  have value : compute s (.Load ⟨2,[]⟩) = .ok (number n .Usize,s) := by
    simp [compute,read,must,bind,Except.bind,EchoReceive.numberFree,require,pure,Except.pure]
  obtain ⟨slot,prior⟩ := write loadAt value
  have wide : n+1 ≤ rounds := by unfold bytes at inside;unfold rounds;omega
  have one : readOperand t.data (.Const (.Int "1" .Usize)) = some (number (1:Nat) .Usize,t.data) := by cbv
  have evaluateSum := plus (.inr rfl) (copy slot (numberLive ..) (EchoReceive.numberFree ..)) one wide
  obtain ⟨new,old⟩ := write inc evaluateSum
  obtain ⟨atSlot,kept⟩ := mutate new set
  have fixed := (prior 1 (by decide)).trans cap
  exact ⟨atSlot,(kept 1 (by decide)).trans ((old 1 (by decide)).trans fixed),by simp [Previous.next]⟩

#print axioms receiveStep
#print axioms drainStep
#print axioms sendStep
#print axioms shiftStep
#print axioms frameStep
end Makoto.S1.Raw.EchoBudget.Guards
