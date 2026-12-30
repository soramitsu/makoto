import HostMixedShutdownGuardsDescent
import HostMixedShutdownGuardsRoom
import HostMixedShutdownWorkerScannerGrants

/-! On the funded worker, data progress at the taken parser
    guards suffices for the scheduler's entire scanner clock
    obligation. No assumption about the parser's exit is used. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Budget} {a : Advice}
    {i n k h j : Nat} {t : Tokens} {s : Watch} {op : Op}
    {c : Config Window} {cs : List Advice}
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
open Raw.Full Raw.Full.Goal

variable {m u v : Mem} {d : Config Window} {r : Watch}
variable {q z w : Mutex.Start} {g frame sender : Func} {decl : Out}
    {x y : Int} {body : EchoStart.Body} {sp : Span}
    {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {store : Full.Store}
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Continuous.Duration.SharedEntry (Read frameState used)
variable {code : Block}

theorem parserReady [Meaning] (ok : checked p = true)
    (issued : Continuous.Duration.SharedEntry.Prefix p f g decl body worker x y z q w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (fn : frame.body = some code) (input : Read w x y store) :
    Ready p worker (parser (used w x)) (frameState w x body inner frame code store).active := by
  have cap : used w x ≤ bytes := by
    have size := input.start.bound
    unfold used bytes
    omega
  refine ⟨inParser,parserBound cap,?_⟩
  exact descend (saved := w.ctrl.saved) point fn (openedPaid ok issued point store)

def ParserSamples (p : Schema.Program) (b : Budget) :=
  Workers.AtParser p b (fun g r w x _ _ _ _ => Samples p g b r (parser (used w x)))

theorem parserRooms (ok : checked p = true) (progress : ParserSamples p worker) :
    Workers.ParserRooms p worker := by
  intro meaning f g decl body x y z q w ran frame sender sp sites inner point loc ops bundle
    accepted pos waiter depth room yes a received read typedAt code fn
  dsimp only
  intro parked
  have data : Samples p g worker (frameState w x body inner frame code a) (parser (used w x)) :=
    progress ran point bundle accepted pos waiter depth room yes a received read typedAt code fn parked
  exact data.room (parserReady ok ran point fn read)

#print axioms parserReady
#print axioms parserRooms
end Makoto.S1.Raw.EchoBudget.Guards
