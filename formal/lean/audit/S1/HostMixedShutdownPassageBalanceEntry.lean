import HostMixedShutdownPassageBalanceSeed

/-! Both real caller layouts start the same count proof
    using the configured source cap and the actual budget. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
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

variable {act : Mutex.Act} {q : Mutex.Start} {x : Int}

namespace Balance
open Publication (reader model idle readSetup)
variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x₀ : Second emptyObs}
    {plan : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}
    {bs : List UInt8} {due : List Nat} {count : Nat} {flag : Bool}

variable {x : Second emptyObs} {q : Decision.Plan}
open Shallow (tall startNode)

theorem afterSetup (ctx : Context p req r x q addr cap) (source : checked p worker slice = true)
    (lower : Minimum.checked p = true) (good : 0 ≤ descriptor x addr)
    (made : Filled p r x y) (mk : make p req.budget (node req r x q addr y) = some job)
    (room : cap = 0 → (position r x q y).ticks + 29 ≤
      max minimum ((position r x q y).ticks + 10 + slice)) (n : Nat) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    let a := parentAt (node req r x q addr y) job (Decision.code r x q)
    Path p worker slice m cap 0 a n := by
  intro m a
  have ready : Capacity.ready p = true := by
    simp only [checked,Bool.and_eq_true] at source
    exact source.1.1.1.1.1.1.1.1.1
  obtain ⟨l,src,_,_⟩ := observed ctx source
  obtain ⟨z,layout⟩ := src.shape
  obtain ⟨_,loop,_,_,start⟩ := Capacity.enterAt ctx ready good made mk level
  cases Option.some.inj (loop.symm.trans src.loop)
  have late : 38 ≤ a.ctrl.ticks := by
    change 38 ≤ (position r x q y).ticks + 10
    have paid := Minimum.bound ctx lower made
    omega
  obtain ⟨base,live,_⟩ := Capacity.start ctx layout good made mk
  obtain ⟨_,_,_,copy⟩ := Shutdown.Source.verified src.finish layout.fn layout.program
  obtain ⟨_,index,_⟩ := (Option.any_eq_true ..).mp copy
  have enoughSpace := (List.getElem?_eq_some_iff.mp index).choose
  have blank : Blank (store a) := blankStart ctx layout made mk (by omega)
  have slots : LateSlots r.parent a := LateSlots.fromParent ctx layout made mk
  exact seed ctx.frame.bound src layout base live blank slots late rfl start room n

theorem afterLower (ctx : Context p (tall req) r x q addr cap)
    (source : Passage.checked p worker slice = true) (lower : Minimum.checked p = true)
    (good : 0 ≤ descriptor x addr) (made : Filled p r x y) (two : req.budget.depth = 2)
    (mk : make p req.budget (startNode req r x q addr y) = some job)
    (room : cap = 0 → (position r x q y).ticks + 29 ≤
      max minimum ((position r x q y).ticks + 10 + slice)) (n : Nat) :
    let m := model p req service level minimum slice worker
    let a := parentAt (startNode req r x q addr y) job (Decision.code r x q)
    Path p worker slice m cap 0 a n := by
  intro m a
  have ready : Capacity.ready p = true := by
    simp only [Passage.checked,Bool.and_eq_true] at source
    exact source.1.1.1.1.1.1.1.1.1
  obtain ⟨l,src,_,_⟩ := Passage.observed ctx source
  obtain ⟨z,layout⟩ := src.shape
  obtain ⟨_,loop,_,start⟩ := Shallow.Choice.enter ctx ready good made two mk level
  cases Option.some.inj (loop.symm.trans src.loop)
  have late : 38 ≤ a.ctrl.ticks := by
    change 38 ≤ (position r x q y).ticks + 10
    have paid := Minimum.bound ctx lower made
    omega
  rw [Shallow.same two] at mk
  obtain ⟨high,live,_⟩ := Capacity.start ctx layout good made mk
  have base : Capacity.Frame p r.parent a :=
    ⟨⟨high.caller.fn,high.caller.active,high.caller.views⟩,high.saved,high.back,high.held⟩
  obtain ⟨_,_,_,copy⟩ := Shutdown.Source.verified src.finish layout.fn layout.program
  obtain ⟨_,index,_⟩ := (Option.any_eq_true ..).mp copy
  have enoughSpace := (List.getElem?_eq_some_iff.mp index).choose
  have blank : Blank (store a) := blankStart ctx layout made mk (by omega)
  have slots : LateSlots r.parent a := LateSlots.fromParent ctx layout made mk
  exact seed ctx.frame.bound src layout base live blank slots late rfl start room n

#print axioms afterSetup
#print axioms afterLower
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
