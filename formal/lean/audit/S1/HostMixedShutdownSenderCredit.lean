import HostMixedShutdownSenderLogged
import HostMixedShutdownSenderPassage
import HostMixedShutdownGuardsCallee

/-! Transfer the worker's credits into the verified sender.
    A caller cannot run out of time at the call instruction, and
    its loop samples come back unmodified even on a short write. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g sender : Func} {worker b : Raw.Budget}
    {c d e : Config} {m u v : Mem} {a : Raw.Advice} {x : Nested.Stack}
open Raw.EchoBudget.Guards (Watch Bound Caller sampled)
open Raw (erase machine)
variable {view next first : Watch}
    {initial : Config} {before : Mem} {credit : Raw.EchoBudget.Tokens}
open Worker (IOState)
variable {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n sent acc : Nat} {conn : Int} {xs : List Int}
    {h : Calls.State} {s t : Store} {w z : IOState emptyObs}
    {record : Raw.Full.Value} {code : Raw.Block}
    {frame : Func} {sp : Span} {sites : EchoFrameCall.Spans}

def suspended (view : Watch) : Watch := ⟨[],view.here::view.callers⟩

theorem Credit.call (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (fn : sender.body = some code) (room : 0 < h.room)
    (ready : alignedService p g worker (cursor saved body inner j) (data h t w) = true)
    (paid : Credit p worker (cursor saved body inner j) view) :
    j < worker.steps ∧
    Credit p worker (entered (context saved body inner j h t) code) (suspended view) := by
  obtain ⟨_,op⟩ := Scan.indexed (j := 35) (kind := EchoFrameCall.sendOp)
    point (by decide : 8 < 9) rfl
  have active := Continuous.active (Bool.and_eq_true_iff.mp ready).1
  have length : saved.length = h.saved.length := active.sync.1
  have depth : h.room + h.saved.length + 1 = worker.depth := active.sync.2.1
  obtain ⟨toks,bound,prior⟩ := paid
  have time : j < worker.steps := by
    simpa [cursor,EchoStart.cursor,Scan.waiting,spent,machine,Raw.advance,op]
      using Raw.EchoBudget.notSpent prior
  have permit : Raw.EchoBudget.Within toks
      (erase machine (cursor saved body inner j)) {} := trivial
  have later := Raw.EchoBudget.advance prior permit
  simp only [cursor,EchoStart.cursor,Scan.waiting,Raw.step,Raw.dispatch,machine,Raw.advance,op,
    Option.map_some,Raw.fetch,Bool.and_false,Bool.false_eq_true,ite_false,Raw.plan,
    EchoFrameCall.sendOp,Raw.invoke,point.call.access.sendFn,fn,Raw.act,
    show ¬ j + 1 > worker.steps by omega,show ¬ saved.length + 1 ≥ worker.depth by omega] at later
  have after := later.2 rfl
  simp only [Raw.EchoBudget.Tokens.after,erase,Raw.eraseFrame,Raw.eraseCont,List.map_cons,
    Raw.EchoBudget.Guards.atPC op,Bool.and_false,Bool.false_eq_true,ite_false,
    Raw.plan,EchoFrameCall.sendOp,Raw.invoke,point.call.access.sendFn,fn] at after
  exact ⟨time,_,bound.change 7 (.call 5 false false code),after⟩

theorem Logged.caller {origin : Caller}
    (past : Logged p g b initial before first c m view)
    (saved : origin.held (erase machine initial).saved first.callers)
    (different : origin.frame.fid ≠ 5) :
    origin.kept (erase machine c) view := by
  induction past with
  | begin => exact .inl saved
  | @extend c d m u s r a _ actor _ go same seen ih =>
    have prior := ih.resolve_right (fun pair => different (pair.1.symm.trans actor))
    have running : (Raw.step Raw.source p b a (erase machine c)).status = .running := by
      rw [← Raw.simulation machine]
      exact go
    have out := Caller.step prior running seen
    rw [← Raw.simulation machine,Raw.observe,same] at out
    exact out

#print axioms Credit.call
#print axioms Logged.caller
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
