import HostMixedShutdownWorkerForwardScans

/-! Recognize the actual mutex operation, the following stop test
    and the end of the outer block at the callback return point. -/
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


namespace Exit
open EchoStart (cursor)
variable {ticks : Nat} {stop : Bool} {got sent : Int}

def locked (w : Start) (x : Int) (body : EchoStart.Body) (t : Store) (ticks : Nat) :=
  WorkerTurn.install w (cursor w.ctrl.saved ticks (body.inside 16)) (after w x t)

def released (w : Start) (x : Int) (body : EchoStart.Body) (t : Store) (ticks : Nat) :=
  WorkerTurn.install w (cursor w.ctrl.saved (ticks+24) (body.inside 17)) (after w x t)

def outside (w : Start) (x : Int) (body : EchoStart.Body) (t : Store) (ticks : Nat) :=
  WorkerTurn.install w (cursor w.ctrl.saved (ticks+26) body.outside) (after w x t)

def nextRound (w : Start) (x : Int) (body : EchoStart.Body) (t : Store) (ticks : Nat) :=
  WorkerTurn.install w (cursor w.ctrl.saved (ticks+25) (body.top false)) (after w x t)

def tail : Raw.Block → Bool
  | [s,⟨.If (.Copy 18) [⟨.Break 0,49,_⟩] [],48,_⟩] => EchoLock.site s
  | _ => false

def checked (p : Schema.Program) : Bool :=
  EchoLock.program p && EchoLock.Record.recognized p &&
    p.fns[7]?.any fun g => (g.body.bind EchoStart.read).any fun b => tail (b.loop.body.drop 16)

structure Code (p : Schema.Program) (body : EchoStart.Body) : Prop where
  program : EchoLock.program p = true
  recorder : EchoLock.Record.recognized p = true
  lock : ∃ a, body.loop.body[16]? = some ⟨EchoLock.kind,47,a⟩
  branch : ∃ a c, body.loop.body[17]? = some ⟨EchoExit.test c,48,a⟩
  done : body.loop.body[18]? = none

theorem code (point : EchoStart.Worker p g body sp) (ok : checked p = true) :
    Code p body := by
  have read : EchoStart.read body.code = some body := by rfl
  simp only [checked,point.receive.worker,point.body,Option.any_some,Option.bind_some,read,
    Bool.and_eq_true] at ok
  obtain ⟨⟨program,recorder⟩,finish⟩ := ok
  unfold tail at finish
  split at finish <;> try contradiction
  rename_i s c a eq
  refine ⟨program,recorder,⟨s.span,?_⟩,⟨a,c,?_⟩,?_⟩
  · rw [← Nat.add_zero 16,← List.getElem?_drop,eq,List.getElem?_cons_zero]
    exact congrArg some (EchoLock.siteExact finish)
  · change body.loop.body[16+1]? = _
    rw [← List.getElem?_drop,eq]
    rfl
  change body.loop.body[16+2]? = _
  rw [← List.getElem?_drop,eq]
  rfl

structure Counts (t : Store) (got sent : Int) : Prop where
  received : t.locals[16]? = some (number got .U64)
  posted : t.locals[17]? = some (number sent .U64)
  first : Raw.Data.inRange .U64 got = true
  second : Raw.Data.inRange .U64 sent = true

#print axioms code
end Exit
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
