import HostMixedShutdownSenderLoopArithmetic
import HostMixedShutdownSenderLoopFacts

/-! The request slot is never overwritten. The successful cast
    and subsequent assignment advance the observed byte count. -/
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


theorem Facts.step (prior : Facts f h x s) (rule : Rule x k y)
    (hit : Calls.inside f s k = .ok d) : Facts f h y d.data := by
  cases rule with
  | init =>
    cases prior with
    | start req cap =>
      have value : compute s (.Use (.Const (.Int "0" .Usize))) = .ok (number 0 .Usize,s) := by
        have c : readOperand s (.Const (.Int "0" .Usize)) = some (number 0 .Usize,s) := by cbv
        rw [compute,c]
        rfl
      obtain ⟨atSlot,rest⟩ := Guards.write (f := f) (flag := 4) hit value
      exact .zero ⟨atSlot,(rest 2 (by decide)).trans req,cap⟩
  | test =>
    cases prior with
    | ready slots next =>
      exact .test (slots.keep (k := SendLoop.compare) (by decide) hit) next
        (Guards.send (f := f) slots.count slots.requested hit)
  | copy =>
    cases prior with
    | @status _ _ _ z slots past old =>
      have value : compute s (.Use (.Copy 7)) = .ok (number z .I64,s) := by
        rw [compute,EchoReceive.copy old (EchoReceive.numberLive ..) (EchoReceive.numberFree ..)]
        rfl
      obtain ⟨atSlot,rest⟩ := Guards.write (f := f) (flag := 8) hit value
      exact .copied ⟨(rest 4 (by decide)).trans slots.count,
        (rest 2 (by decide)).trans slots.requested,slots.cap⟩ past atSlot
  | check =>
    cases prior with
    | copied slots past old =>
      obtain ⟨flag,rest⟩ := Guards.write (f := f) (flag := 11) hit (statusFlag old)
      exact .checked (slots.keep (k := failed) (by decide) hit) past
        ((rest 8 (by decide)).trans old) flag
  | cast =>
    cases prior with
    | positive slots past old pos =>
      exact .amount (slots.keep (k := SendLoop.amount) (by decide) hit) past
        (SendLoop.cast (f := f) old pos hit) (by omega)
  | sum =>
    cases prior with
    | amount slots past old pos =>
      exact .sum (slots.keep (k := add) (by decide) hit) past
        (increased (f := f) slots.count old hit) pos
  | write =>
    cases prior with
    | sum slots past old pos =>
      obtain ⟨atSlot,rest⟩ := mutate (f := f) (i := 4) old hit
      obtain ⟨more,watch⟩ := past
      exact .ready ⟨atSlot,(rest 2 (by decide)).trans slots.requested,slots.cap⟩
        ⟨_,more,watch,by simp [Previous.next,pos]⟩
  | keep allowed ok => exact prior.keep allowed ok hit

#print axioms Facts.step
end Makoto.S1.Raw.EchoBudget.Guards.SendLoop
