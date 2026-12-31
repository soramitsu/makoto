import HostMixedShutdownDrainLaw

/-! Keep arbitrary receive and frame counts apart. The induction
    hypothesis only resumes on a strictly shorter input window. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Drain
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Worker (IOState)
open Raw.EchoBudget.Guards (Watch)
open EchoReceive (put putOther)
open EchoWriteback (Entry Slots atSlot)
variable {p : Schema.Program} {g f frame sender shift : Func} {b : Raw.Budget}
    {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n u sent acc tick : Nat} {x y got : Int} {xs ys : List Int}
    {h : Calls.State} {s t out : Store} {w z : IOState emptyObs}
    {record : Raw.Full.Value} {sp lo hi : Span} {sites : EchoFrameCall.Spans}
    {view : Watch} {d : Config} {bs : List UInt8}
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
variable {base : Mutex.Start}

structure Source (p : Schema.Program) (g : Func) (b : Raw.Budget) (body : EchoStart.Body) (inner : EchoHandoff.Inner) where
  bytes : List UInt8
  frame : Func
  sender : Func
  shift : Func
  loopSpan : Span
  locations : EchoFrameCall.Spans
  stopSpan : Span
  exitSpan : Span
  same : ∀ q, Raw.Represents bytes q ↔ q = p
  point : EchoHandoff.Bridge p g frame sender body loopSpan locations inner
  write : EchoWriteback.Site p g shift stopSpan exitSpan
  types : Scan.types p = true
  decisions : Scan.Decision.locals p = true
  allocates : Scan.Decision.acceptsRecord p = true
  shiftProof : EchoShiftInput.verified bytes = true
  sendProof : EchoSend.verify bytes = true
  sendFlow : Raw.EchoBudget.Guards.SendLoop.valid p = true
  sendCheck : Send.check p = true
  sendTypes : writeTypes p = true
  shiftCheck : Slide.check p = true
  shiftFlow : Raw.EchoBudget.Guards.ShiftLoop.valid p = true
  parser : Parse p g b body inner
  charges : Charges p sender

def Eval (p : Schema.Program) (b : Raw.Budget) (base : Mutex.Start) (y : Int)
    (c : Config) (t : Store) (w : IOState emptyObs) :=
  Workers.evaluate p b y (WorkerTurn.install base c (data base.data.host.calls t w)) = true

def At (p : Schema.Program) (g : Func) (b : Raw.Budget) (base : Mutex.Start)
    (x y : Int) (body : EchoStart.Body) (inner : EchoHandoff.Inner) (n u : Nat) : Prop :=
  ∀ {t io xs acc j got}, Held x y got n t → EchoFrameCall.Start t x xs u acc →
    let c := atRange base.ctrl.saved body inner j
    let m := data base.data.host.calls (EchoFrameCall.headState t u) io
    alignedService p g b c m = true → Credit p b c (watch n u) → Rounds.Charged io →
    Eval p b base y c (EchoFrameCall.headState t u) io

theorem back {c : Config} (who : EchoReceive.Caller p g base.data.host.calls)
    (edge : Passage p g b c (data base.data.host.calls s w) d (data base.data.host.calls t z))
    (actor : c.live.fid = d.live.fid) (goal : Eval p b base y d t z) :
    Eval p b base y c s w := by
  obtain ⟨n,path,rank⟩ := edge
  have before : Before p g b n (WorkerTurn.install base c (data base.data.host.calls s w))
      (WorkerTurn.install base d (data base.data.host.calls t z)) :=
    ⟨path,who.fn,actor,rfl,fun _ _ => rfl,
      Nat.le_trans (Nat.le_of_eq (Nat.add_assoc ..).symm) (Nat.add_le_add_right rank 1)⟩
  obtain ⟨k,ok⟩ := Workers.evaluated.mp goal
  exact Workers.evaluated.mpr ⟨k,Workers.rewind before ok⟩

theorem finish {flag : Bool} (lock : Lock p g b base x y body n)
    (who : EchoReceive.Caller p g base.data.host.calls)
    (held : Held x y got n t) (charged : Rounds.Charged w)
    (slots : Slots t) (count : t.locals[17]? = some (number acc .U64))
    (bound : acc ≤ 4096) (stop : t.locals[18]? = some (bit flag))
    (ready : alignedService p g b (lockAt base.ctrl.saved body j) (data base.data.host.calls t w) = true)
    (paid : Credit p b (lockAt base.ctrl.saved body j) (Workers.roundWatch n))
    (again : flag = false → ∃ bs u, EchoStart.Round t x bs u n) :
    Eval p b base y (lockAt base.ctrl.saved body j) t w :=
  lock t w j flag got acc charged (activeType who ready) held.reserved slots.owners
    ⟨held.received,count,held.valid,EchoReceive.extent bound⟩ stop paid again

#print axioms back
#print axioms finish
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Drain
