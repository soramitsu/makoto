import HostMixedShutdownGuardsInfer

/-! One Boolean judgment with no proposed route and no search parameter.
    The equivalence concerns guarded paths. -/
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
variable {ns : List Nat} {e : Continuous.Counter}

def finishes (p : Schema.Program) (f : Func) (b : Budget) (s : Watch)
    (y : Int) (w : Mutex.Start) :=
  (inferRoute p f b (Continuous.Early.allowance b w) s w).any
    (Continuous.Terminal.check p b y)

theorem Ready.iffRoute (ready : Ready p b s w) (slot : p.fns[7]? = some f) :
    finishes p f b s y w = true ↔
      ∃ n ns e, route p f b n ns s w = some e ∧
        Continuous.Terminal.check p b y e = true := by
  simp only [finishes,Option.any_eq_true]
  constructor
  · rintro ⟨out,path,last⟩
    obtain ⟨n,ns,hit⟩ := (ready.exactRoute slot).mp path
    exact ⟨n,ns,out,hit,last⟩
  rintro ⟨n,ns,out,hit,last⟩
  exact ⟨out,(ready.exactRoute slot).mpr ⟨n,ns,hit⟩,last⟩

theorem Ready.finished (ready : Ready p b s w) (slot : p.fns[7]? = some f)
    (ok : finishes p f b s y w = true) :
    Workers.evaluate p b y w = true := by
  obtain ⟨_,_,_,hit,last⟩ := (ready.iffRoute slot).mp ok
  exact ready.evaluate slot hit last

#print axioms Ready.iffRoute
#print axioms Ready.finished
end Makoto.S1.Raw.EchoBudget.Guards
