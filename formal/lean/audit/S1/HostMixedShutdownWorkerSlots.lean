import HostMixedShutdownWorkerPath

/-! Check the local types before each write through the first
    receive. Both saved caller rights and frame depth are preserved. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Walk
variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}
    {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {c d e : Config} {m u v : Mem} {n r : Nat}

def host (w : Start) (s : Store) : Mem :=
  ⟨Machine.put w.data.host.calls s,w.data.host.world,w.data.host.tape⟩

def middle (w : Start) (x : Int) (s : Store) := after w x s



structure Stages (p : Schema.Program) (g : Func) (x y : Int) : Prop where
  entryAt : typed p g (EchoStart.entry x y) = true
  buffer : typed p g (EchoStart.allocated x y) = true
  length : typed p g (EchoStart.used x y) = true
  init : typed p g (EchoStart.initialized x y) = true
  gate : typed p g (EchoStart.guarded (EchoStart.initialized x y) 0) = true
  inc : typed p g (EchoStart.bumped (EchoStart.initialized x y) 0) = true
  count : typed p g (EchoStart.counted (EchoStart.initialized x y) 0) = true
  test : typed p g (testedInput x y) = true
  space : typed p g (EchoReceive.space (testedInput x y) 0) = true

theorem stages (point : EchoStart.Worker p g body sp)
    (signed : Raw.Data.inRange .I64 x = true) (range : Raw.Data.inRange .U64 y = true) :
    Stages p g x y := by
  have decl := point.receive.types
  simp only [EchoReceive.declared,Bool.and_eq_true] at decl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,sock⟩,buf⟩,usedAt⟩,size⟩,_⟩,_⟩,_⟩,_⟩ := decl
  have start := EchoStart.initialType (p := p) g point.width sock point.parent signed range
  have arr := encodeArray p (EchoStart.bytes 4096)
  rw [show (EchoStart.bytes 4096).length = 4096 by exact List.length_replicate] at arr
  have fill := localWrite start buf (Static.hasFits (by rfl) (Static.widen arr))
  have count := localWrite (v := number 0 .Usize) fill usedAt
    (Static.hasFits (by rfl) (.number (by decide)))
  have rounds := localWrite (v := number 0 .U64) count point.round
    (Static.hasFits (by rfl) (.number (by decide)))
  have gate := localWrite (v := bit true) rounds point.condition (Static.hasFits (by rfl) .bit)
  have inc := localWrite (v := number 1 .U64) gate point.increment
    (Static.hasFits (by rfl) (.number (by decide)))
  have copy := localWrite (v := number 1 .U64) inc point.round
    (Static.hasFits (by rfl) (.number (by decide)))
  have endAt := localWrite (v := bit false) copy point.atEnd (Static.hasFits (by rfl) .bit)
  exact ⟨start,fill,count,rounds,gate,inc,copy,endAt,
    localWrite (v := number 4096 .Usize) endAt size (Static.hasFits (by rfl) (.number (by decide)))⟩

variable [Meaning]

structure Layout (p : Schema.Program) (g : Func) (body : EchoStart.Body) (sp : Span)
    (b : Raw.Budget) (x y : Int) (w : Start) : Prop where
  point : EchoStart.Worker p g body sp
  room : 20 ≤ b.steps
  ctrl : w.ctrl = EchoStart.cursor w.ctrl.saved 1 [.block ⟨body.code,0⟩]
  first : w.data.host = host w (EchoStart.entry x y)
  who : EchoReceive.Caller p g w.data.host.calls
  range : Raw.Data.inRange .I64 x = true
  types : Stages p g x y
  before : ∀ {s}, typed p g s = true → ∀ n stack,
    alignedService p g b (EchoStart.cursor w.ctrl.saved n stack) (host w s) = true
  during : ∀ {s}, typed p g s = true → ∀ n stack,
    alignedService p g b (EchoStart.cursor w.ctrl.saved n stack) (middle w x s) = true

theorem layout (call : Transfer p f g decl body b duo x y z q w)
    (point : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter)
    (depth : 1 < b.depth) (room : 20 ≤ b.steps) : Layout p g body sp b x y w := by
  have h := call.carried
  have aligned := serviceShape (t := EchoStart.entry x y) call sites depth
  refine ⟨point,room,?_,?_,⟨point.receive.worker,by rw [h.service],
    by rw [h.service],point.receive.types⟩,h.ranges.1,stages point h.ranges.1 h.ranges.2,
    fun {s} ok => aligned s ok,fun {s} ok => aligned s ok⟩
  · obtain ⟨_,_,_,_,_,_,_,ctrl,_⟩ := h.controls
    rw [ctrl]
    rfl
  have put : Machine.put w.data.host.calls (EchoStart.entry x y) = w.data.host.calls := by
    unfold Machine.put
    rw [h.service]
    exact congrArg (fun a => {w.data.host.calls with live := a}) h.service.symm
  rw [host,put]

#print axioms stages
#print axioms layout
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
