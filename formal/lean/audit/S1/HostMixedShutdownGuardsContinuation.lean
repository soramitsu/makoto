import HostMixedShutdownGuardsResumed
import HostMixedShutdownGuardsEvaluate

/-! Only the post-call instructions, their actual guard samples
    and the terminal counter remain to check after a parser result.
    The checked prefix already pays for the borrow and the parser. -/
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
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Continuous.Duration.SharedEntry (frameState used)
open Continuous.Duration.SharedEntry.Walk.Scan (Restart resumed)

def Finish (p : Schema.Program) (g : Func) (b : Budget) (y : Int)
    (s : Watch) (w : Mutex.Start) : Prop :=
  ∃ n ns e, route p g b n ns s w = some e ∧ Continuous.Terminal.check p b y e = true

def AfterParser (p : Schema.Program) (b : Budget) :=
  Workers.AtParser p b (fun g r w x y body inner a =>
    ∀ j, Restart p g b r w x body inner a j →
      let v := resumed w x body inner a j
      Ready p b (draining (used w x)) v → Finish p g b y (draining (used w x)) v)

theorem returns (ok : checked p = true) (progress : ParserSamples p worker)
    (rest : AfterParser p worker) :
    Workers.Returns p worker := by
  intro meaning f g decl body x y z q w ran frame sender sp sites inner point loc ops bundle
    accepted pos waiter depth room yes a received read typedAt code fn
  dsimp only
  intro parked j back
  have data : Samples p g worker (frameState w x body inner frame code a) (parser (used w x)) :=
    progress ran point bundle accepted pos waiter depth room yes a received read typedAt code fn parked
  have ready := resumedReady (parserReady ok ran point fn read) data back
  obtain ⟨n,ns,e,path,done⟩ := rest ran point bundle accepted pos waiter depth room yes
    a received read typedAt code fn parked j back ready
  exact ready.evaluate point.worker.receive.worker path done

#print axioms returns
end Makoto.S1.Raw.EchoBudget.Guards
