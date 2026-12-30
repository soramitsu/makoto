import HostMixedShutdownWorkerExitBranch

/-! The two post-lock paths have different search lengths but the
    same memory. Carry a successful suffix back over either one. -/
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

def destination (w : Start) (x : Int) (body : EchoStart.Body) (t : Store)
    (ticks : Nat) (stop : Bool) :=
  if stop then outside w x body t ticks else nextRound w x body t ticks

theorem resume (ops : Code p body) (h : Layout p g body sp b x y w)
    (fit : typed p g t = true) (flag : t.locals[18]? = some (bit stop))
    (room : ticks+27 ≤ b.steps) :
    ∃ n, Before p g b n (released w x body t ticks) (destination w x body t ticks stop) := by
  cases stop
  · refine ⟨4,again ops h fit flag room,h.point.receive.worker,rfl,rfl,fun _ _ => rfl,?_⟩
    change 4 + (10 * (b.steps - (ticks+25)) + (5 + (w.ctrl.saved.map Raw.bill).sum) + 1) ≤
      10 * (b.steps - (ticks+24)) + (9 + (w.ctrl.saved.map Raw.bill).sum) + 1
    omega
  refine ⟨2,leave ops h fit flag room,h.point.receive.worker,rfl,rfl,fun _ _ => rfl,?_⟩
  change 2 + (10 * (b.steps - (ticks+26)) + (3 + (w.ctrl.saved.map Raw.bill).sum) + 1) ≤
    10 * (b.steps - (ticks+24)) + (9 + (w.ctrl.saved.map Raw.bill).sum) + 1
  omega

theorem longest {a : Continuous.Counter} {locks : Nat}
    (ops : Code p body) (h : Layout p g body sp b x y w)
    (d : Child.Dispatch p g body z b duo x y q w) (words : Counts t got sent)
    (fit : typed p g t = true) (flag : t.locals[18]? = some (bit stop))
    (room : ticks+27 ≤ b.steps) (depth : 4 ≤ b.depth)
    (tail : Early.longest p b n (destination w x body t ticks stop) = some (a,locks)) :
    Early.longest p b (n+1) (locked w x body t ticks) = some (a,locks+1) := by
  obtain ⟨_,path⟩ := resume ops h fit flag room
  have later := path.longest tail
  have id : (ticket w x body t ticks got sent).request.id = 1 := rfl
  rw [Early.longest,atLock ops h.point room]
  simp only [Option.bind_eq_bind,Option.bind_some,inspected ops h d words fit room depth,
    id,guard,ite_true,pure,paid,later]

#print axioms resume
#print axioms longest
end Exit
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
