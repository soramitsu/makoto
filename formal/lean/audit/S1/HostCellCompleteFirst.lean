import HostCellCompleteProgram
import EchoWorkerPublishStep

/-! Match the first invocation of the separately budgeted inner-loop
    proof with the actual machine state suspended at site 35. The
    parser result alone would not identify the live caller store. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Complete
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open Positive (used prefixBytes)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

open Worker (IOState)
open Worker.Inner (Steps Ends Framed Count Bundle)

def io (v : Start) : IOState emptyObs := ⟨v.data.host.world,v.data.host.tape⟩

def First (p : Schema.Program) (sender : Func) (v w : Start) (r : Positive.Suspended)
    (j l : Span) (base : Meaning) (allowance : Raw.Budget) (fuel : Nat) : Prop :=
  ∃ s mid sent progress z,
    r.active.data.host = send w v sender s ∧
    Count p sender v.data.host.calls j l 1 base allowance fuel (io v) z
      s mid (buffer w) (used w) (Parser.length w) sent 0 progress

variable {p : Schema.Program} {f frame sender shift : Func} {b : EchoStart.Body}
    {next j l : Span} {sp : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {w v : Start} {s t mid : Store} {code : Raw.Block} {r : Positive.Suspended}
    {base : Meaning} {allowance : Raw.Budget} {fuel bound : Nat}
    {result : EchoBuffer.Result (IOState emptyObs)}

private theorem agree {n sent : Nat} {z : IOState emptyObs} {progress : Raw.Full.Value}
    (point : EchoHandoff.Bridge p f frame sender b next sp inner)
    (back : Parser.Restored w b inner t v)
    (ran : run p f 9 v.ctrl v.data.host = some (.done r.active.ctrl r.active.data.host))
    (body : sender.body = some code) (below : v.ctrl.saved.length = 1) (complete : Line w)
    (framed : Framed p frame v.data.host.calls sp t s (io v) (buffer w) (used w) n)
    (count : Count p sender v.data.host.calls j l 1 base allowance fuel (io v) z
      s mid (buffer w) (used w) n sent 0 progress) :
    First p sender v w r j l base allowance fuel := by
  have eq := framed.decision.exactLength
  rw [EchoBuffer.first,complete.written] at eq
  change n = Parser.length w at eq
  subst n
  have current : store v = EchoFrameCall.returned t (used w) (Parser.length w) := by
    rw [store,back.host]; rfl
  have ops := framed.branch
  rw [← current] at ops
  let mem : Mem := {v.data.host with calls := HostLive.Machine.put v.data.host.calls s}
  change EchoReceive.Trace p _ v.data.host mem at ops
  have call := count.openSend
  cases call with | step invoke done =>
  cases done
  change HostLive.Machine.perform p mem EchoFrameCall.sendOp =
    .ok ⟨send w v sender s,{},none⟩ at invoke
  rcases control point body back.worker back.ticks.2 below complete.nonzero complete.finite ops invoke
    with ⟨_,_,stopped,_⟩ | ⟨_,moved⟩
  · rw [ran] at stopped; cases stopped
  · rw [ran] at moved
    exact ⟨_,_,_,_,_,(Result.done.inj (Option.some.inj moved)).2,count⟩

theorem first {last : Store}
    (point : EchoHandoff.Bridge p f frame sender b next sp inner)
    (back : Parser.Restored w b inner t v)
    (ran : run p f 9 v.ctrl v.data.host = some (.done r.active.ctrl r.active.data.host))
    (entry : Entry p w v b inner sender code t s r)
    (steps : Steps p frame sender shift v.data.host.calls sp j l 1 base allowance fuel
      t (io v) (buffer w) (used w) 0 last result) :
    First p sender v w r j l base allowance fuel := by
  have below : v.ctrl.saved.length = 1 := by
    have depth := entry.depth
    rw [entry.exactly] at depth
    change (pending b inner 9 :: v.ctrl.saved).length + 1 = 3 at depth
    simp only [List.length_cons] at depth
    omega
  have positive : 0 < used w := by
    have := entry.line.nonzero
    have := entry.line.within
    omega
  have size : EchoBuffer.first (buffer w) (used w) = Parser.length w := by
    rw [EchoBuffer.first,entry.line.written]; rfl
  generalize count : used w = n at steps
  cases steps with
  | empty => omega
  | wait framed =>
    rw [count,← framed.decision.exactLength] at size
    exact absurd size.symm entry.line.nonzero
  | full framed =>
    rw [count,← framed.decision.exactLength] at size
    exact absurd size.symm entry.line.finite
  | short framed tally _ | next framed tally _ _ =>
    subst n
    exact agree point back ran entry.body below entry.line framed tally

#print axioms first

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Complete
