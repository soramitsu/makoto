import HostMixedShutdownWritebackLoop
import HostMixedShutdownGuardsCompare

/-! A new body entry needs a strict decrease in the live byte
    count. Empty buffers leave the loop and discard its sample. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Slide
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Worker (IOState)
open Raw.EchoBudget.Guards (Watch Bound Caller sampled)
open Raw (erase machine)
variable {p : Schema.Program} {g f shift : Func} {worker b : Raw.Budget}
    {x : Context} {c d e : Config} {m u v : Mem} {s t : Store} {a : Raw.Advice}
    {first view next : Watch} {initial : Config} {before : Mem} {answer : Calls.State}
variable {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n acc : Nat} {xs ys : List Int} {h : Calls.State} {w : IOState emptyObs}
    {code : Raw.Block} {start leave : Span}
open EchoWriteback (Entry Slots atSlot)
open EchoReceive (put putOther)
open Raw.EchoBudget.Guards (Sample Previous read sample readOf natural)

def resume (saved : EchoStart.Saved) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (j n : Nat) := if 0 < n then EchoStart.cursor saved j (Scan.waiting body inner 0)
    else lockAt saved body j

def sampleAfter (view : Watch) (n : Nat) :=
  if 0 < n then view.take (.drain n) else view.pop

theorem readLength (slots : Slots t) (used : t.locals[5]? = some (number n .Usize)) :
    read (EchoFrameCall.headState t n) 7 22 (.Copy 19) = some (.drain n) := by
  apply readOf
  · exact atSlot slots (by decide) _
  have current : (EchoFrameCall.headState t n).locals[5]? = some (number n .Usize) :=
    (putOther (by decide : 19 ≠ 5)).trans used
  simp [sample,natural current]

theorem checked (slots : Slots t) (used : t.locals[5]? = some (number k .Usize))
    (prior : view.here.head? = some (.seen (.drain n))) (shorter : k < n) :
    view.check p (erase machine (atTest saved body inner j)) (EchoFrameCall.headState t k)
      {condition := decide (0 < k)} = some (sampleAfter view k) := by
  have read := readLength slots used
  cases top : view.here with
  | nil => simp [top] at prior
  | cons prev rest =>
    simp only [top,List.head?_cons,Option.some.injEq] at prior
    subst prev
    by_cases yes : 0 < k <;>
      simp [sampleAfter,yes,Watch.check,atTest,erase,EchoStart.cursor,Raw.eraseFrame,Raw.eraseCont,
        Scan.scanLoop,top,read,Previous.next,shorter,guard]

theorem again (source : Nested.After.Source inner start leave)
    (who : EchoReceive.Caller p g h) (types : Scan.types p = true)
    (slots : Slots t) (used : t.locals[5]? = some (number k .Usize))
    (ready : alignedService p g worker (ending saved body inner j) (data h t w) = true)
    (paid : Credit p worker (ending saved body inner j) view)
    (prior : view.here.head? = some (.seen (.drain n))) (shorter : k < n) :
    let d := resume saved body inner (j+2) k
    let m := data h (EchoFrameCall.headState t k) w
    Passage p g worker (ending saved body inner j) (data h t w) d m ∧
      alignedService p g worker d m = true ∧ Credit p worker d (sampleAfter view k) := by
  obtain ⟨path,fit,left,branch⟩ := toTest source who types slots used ready paid
  intro d m
  have go : (Raw.step machine p worker {condition := decide (0 < k)}
      (atTest saved body inner (j+2))).status = .running ∧
      (Raw.step machine p worker {condition := decide (0 < k)}
        (atTest saved body inner (j+2))).state = d := by
    by_cases yes : 0 < k <;>
      simp only [d,resume,atTest,EchoStart.cursor,Raw.step,Raw.dispatch,Raw.phaseStep,
        Bool.false_eq_true,ite_false,yes,decide_true,decide_false,ite_true] <;> exact ⟨rfl,rfl⟩
  obtain ⟨edge,after⟩ := left.expense (u := m) rfl (by change (22 : Nat) < 47;decide)
    fit branch go (checked slots used prior shorter)
  refine ⟨path.chain edge,?_,after⟩
  unfold d resume
  split <;> exact during who fit (activeType who fit)

#print axioms readLength
#print axioms checked
#print axioms again
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Slide
