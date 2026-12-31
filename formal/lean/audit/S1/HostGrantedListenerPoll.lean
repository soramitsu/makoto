import HostGrantedListenerFork

/-! The uncapped listener never takes the finite-capacity drain
    branch. Its retry and successful accept both preserve the cursor.
    A denied launch resumes the same read loop after the charge. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

namespace ListenerSteps
variable {b : Raw.Budget} {i tag now : Nat} {sp : Shutdown.Spans}
    {s t : Mutex.Table} {yes : Bool}

local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

variable {act : Mutex.Act} {q : Mutex.Start} {x : Int}

namespace Balance.Handles
open Publication (reader model idle readSetup)
variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x₀ : Second emptyObs}
    {plan : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}
    {bs : List UInt8} {due : List Nat} {count : Nat} {flag : Bool}


theorem recurring (src : Source p f body l worker slice)
    (parent : Polling.Ready p f body l fd 0 total v) (current : v.data.next = 2)
    (n : Nat) : Route system n v := by
  induction n generalizing total v with
  | zero => exact .stop
  | succ n ih =>
    let base := Clock.renew p service minimum slice worker
    obtain ⟨mark,read⟩ := src.read
    obtain ⟨hi,lo,ops⟩ := src.operations
    have enough : 0 = 0 ∨ total < 0 := .inl rfl
    obtain ⟨flag,w,hit,_,result⟩ :=
      parent.next.poll (level := level) (minimum := minimum) src.loop read ops enough src.wide
    have spare := parent.next.retains src.loop read ops enough parent.free src.wide hit
    have fresh := parent.next.lateSlots src.loop read ops enough parent.slots src.wide hit
    have ready := parent.next.waiting (level := level) src.loop parent.late
    have step := ready.dispatch (m := OptionStep.returning p level minimum slice worker base)
      (worker := worker) (minimum := minimum) (slice := slice) (b := caller) (o := o)
    rw [hit] at step
    have trace := Listener.Configured.received hit
    have late := Nat.le_trans parent.late (Nat.le_of_lt trace.time.1)
    have size := readAt hit current
    refine .localStep (retained parent.next.held current) (by rw [src.header parent];decide) step ?_
    cases flag with
    | true =>
      simp only [if_true] at result
      exact ih ⟨⟨result.2,spare,late⟩,fresh⟩ size
    | false =>
      simp only [Bool.false_eq_true,if_false] at result
      exact forkRoute src result.2 spare fresh late size (fun _ h => ih h)

theorem firstRead (src : Source p f body l worker slice)
    (here : InLoop p f body l fd 0 v) (fresh : Blank (store v))
    (slots : LateSlots f v) (late : 38 ≤ v.ctrl.ticks) (current : v.data.next = 2)
    (n : Nat) : Route system n v := by
  induction n generalizing v with
  | zero => exact .stop
  | succ n ih =>
    let base := Clock.renew p service minimum slice worker
    obtain ⟨mark,read⟩ := src.read
    obtain ⟨hi,lo,ops⟩ := src.operations
    obtain ⟨flag,w,hit,result⟩ := here.read (level := level) (minimum := minimum)
      src.loop read ops src.wide
    have blank := (here.stable fresh src.loop read ops src.wide _ _ _ hit).1
    have kept := (LateSlots.prepared here slots src.loop read ops src.wide _ _ _ hit).1
    obtain ⟨pc,ready⟩ := src.firstHeader (level := level) here late
    have step := ready.dispatch (m := OptionStep.returning p level minimum slice worker base)
      (worker := worker) (minimum := minimum) (slice := slice) (b := caller) (o := o)
    rw [hit] at step
    have size := readAt hit current
    have trace := Listener.Configured.received hit
    have time := Nat.le_trans late (Nat.le_of_lt trace.time.1)
    refine .localStep (inLoop here current) (by rw [pc];decide) step ?_
    cases flag with
    | true =>
      simp only [if_true] at result
      exact ih result blank kept time size
    | false =>
      simp only [Bool.false_eq_true,if_false] at result
      exact forkRoute src (openFork result read ops) (result.spare read ops blank)
        kept time size (fun _ h count => recurring src h count n)

#print axioms recurring
#print axioms firstRead

end Balance.Handles
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
