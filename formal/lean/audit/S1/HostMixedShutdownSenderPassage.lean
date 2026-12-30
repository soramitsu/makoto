import HostMixedShutdownSenderCall
import HostMixedShutdownSenderRun

/-! Replay from the caller instruction, reporting the first
    unavailable tick if the worker has insufficient allowance.
    Successful return restores the measured caller, world and tape. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g sender : Func} {worker b : Raw.Budget}
    {c d e : Config} {m u v : Mem} {a : Raw.Advice} {x : Nested.Stack}
open Worker (IOState)
variable {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n sent acc : Nat} {conn : Int} {xs : List Int}
    {h : Calls.State} {s t : Store} {w z : IOState emptyObs}
    {record : Raw.Full.Value} {code : Raw.Block}
    {frame : Func} {sp : Span} {sites : EchoFrameCall.Spans}
variable {bs : List UInt8}

def returned (saved : EchoStart.Saved) (body : EchoStart.Body)
    (inner : EchoHandoff.Inner) (tick : Nat) : Config :=
  EchoStart.cursor saved tick (Scan.waiting body inner 9)

def Passage (p : Schema.Program) (g : Func) (b : Raw.Budget)
    (c : Config) (m : Mem) (d : Config) (u : Mem) :=
  ∃ steps, Segment p g b steps c m d u ∧ steps + Raw.rank b d ≤ Raw.rank b c

theorem passage (first : Segment p g worker 1 c m d u)
    (rank : 1 + Raw.rank worker d ≤ Raw.rank worker c)
    (trail : Trail p g worker d u e v) :
    Passage p g worker c m e v := by
  obtain ⟨steps,path,bound⟩ := trail.segment
  exact ⟨1+steps,first.chain path,by omega⟩

theorem replay [Meaning] (same : ∀ q, Raw.Represents bs q ↔ q = p)
    (verified : EchoSend.verify bs = true) (checked : check p = true)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (who : EchoReceive.Caller p g h) (room : 0 < h.room)
    (input : EchoFrameCall.Start s conn xs n acc) (choice : EchoFrameCall.Decision s t xs n k)
    (positive : 0 < k) (inside : k ≤ n)
    (ready : alignedService p g worker (cursor saved body inner j) (data h t w) = true) (time : j < worker.steps) :
    ∃ code z sent record, sender.body = some code ∧
      Receipt p sender h conn xs n k acc t w z sent record ∧
      let x := context saved body inner j h t
      ∃ d u, Passage p g worker (cursor saved body inner j) (data h t w) d u ∧
        Trail p g worker (entered x code) (sending h sender t conn xs k w) d u ∧
        d.ticks ≤ worker.steps ∧
        ((spent Raw.machine worker d = true ∧ d.live.fid = 5 ∧ d.saved = x.caller::x.below) ∨
          (d = returned saved body inner d.ticks ∧ j+1 < d.ticks ∧
            u = data h (EchoFrameCall.restored t record sent) z)) := by
  obtain ⟨code,z,sent,record,fn,receipt,d,u,trail,goal⟩ :=
    execute same verified checked point who room input choice inside ready
  obtain ⟨edge,rank⟩ := call point who room input choice positive inside ready fn time
  refine ⟨code,z,sent,record,fn,receipt,d,u,passage edge rank trail,trail,
    (trail.inTime time).2,?_⟩
  rcases goal with spent|⟨front,rest,clock,endAt⟩
  · exact .inl spent
  right
  refine ⟨?_,clock,endAt⟩
  rw [show d = (⟨d.live,d.saved,d.ticks⟩ : Config) from rfl,front,rest]
  rfl

theorem cutoff (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (late : worker.steps ≤ j) :
    spent Raw.machine worker (cursor saved body inner j) = true := by
  obtain ⟨_,op⟩ := Scan.indexed (j := 35) (kind := EchoFrameCall.sendOp)
    point (by decide : 8 < 9) rfl
  simp [spent,cursor,EchoStart.cursor,Scan.waiting,Raw.machine,Raw.advance,op,late]

#print axioms passage
#print axioms replay
#print axioms cutoff
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send
