import HostMixedShutdownDrainHeld
import HostMixedShutdownWorkerRoundCharged

/-! State the recording lock continuation and the entry at site 24.
    Both use the charged host world and the remaining tape. -/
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

def atRange (saved : EchoStart.Saved) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (j : Nat) := EchoStart.cursor saved j (Scan.waiting body inner 0)

def parsed (saved : EchoStart.Saved) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (j : Nat) := EchoStart.cursor saved j (Scan.waiting body inner 2)

def Lock (p : Schema.Program) (g : Func) (b : Raw.Budget) (base : Mutex.Start)
    (x y : Int) (body : EchoStart.Body) (n : Nat) : Prop :=
  ∀ t io tick stop got sent, Rounds.Charged io → typed p g t = true →
    Finish.Reserved x y t → EchoClose.Free t → Exit.Counts t got sent →
    t.locals[18]? = some (bit stop) →
    Credit p b (lockAt base.ctrl.saved body tick) (Workers.roundWatch n) →
    (stop = false → ∃ bs u, EchoStart.Round t x bs u n) →
    Workers.evaluate p b y (Rounds.atLock base io body t tick) = true

def Reach (p : Schema.Program) (g : Func) (b : Raw.Budget) (base : Mutex.Start)
    (x y : Int) (body : EchoStart.Body) (inner : EchoHandoff.Inner) (n : Nat) : Prop :=
  ∀ {t io xs index acc j got}, Held x y got n t → EchoFrameCall.Start t x xs index acc →
    let c := atRange base.ctrl.saved body inner j
    let m := data base.data.host.calls (EchoFrameCall.headState t index) io
    alignedService p g b c m = true → Credit p b c (watch n index) → Rounds.Charged io →
    Workers.evaluate p b y (WorkerTurn.install base c m) = true

def Parse (p : Schema.Program) (g : Func) (b : Raw.Budget) (body : EchoStart.Body)
    (inner : EchoHandoff.Inner) : Prop :=
  ∀ {h saved x t io xs u acc j view}, EchoReceive.Caller p g h → 0 < h.room →
    EchoFrameCall.Start t x xs u acc →
    let c := atRange saved body inner j
    let m := data h (EchoFrameCall.headState t u) io
    alignedService p g b c m = true → Credit p b c view →
    ∃ tick, let d := parsed saved body inner tick
            let a := data h (EchoFrameCall.returned t u (EchoBuffer.first xs u)) io
            Passage p g b c m d a ∧ alignedService p g b d a = true ∧ Credit p b d view

def Charges (p : Schema.Program) (sender : Func) : Prop :=
  ∀ {h x xs u k acc s w z sent record},
    Receipt p sender h x xs u k acc s w z sent record → Rounds.Charged w → Rounds.Charged z

theorem Held.edited (held : Held x y got n s) (edits : Writes s t) :
    Held x y got n t := by
  induction edits with
  | keep => exact held
  | set _ slot ih => exact ih.write slot _

#print axioms Held.edited
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Drain
