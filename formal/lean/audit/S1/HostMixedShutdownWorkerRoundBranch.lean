import HostMixedShutdownWorkerRoundCount

/-! The round limit and a full 4096-byte buffer both lead directly
    to the close cursor. A shorter live buffer reaches the next read. -/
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


namespace Rounds
open EchoStart (cursor)
variable {tick index : Nat} {bs : Host.Bytes}
open EchoReceive (put putOther)
open Finish (Reserved)


def atRead (w : Start) (x : Int) (body : EchoStart.Body) (t : Store) (tick : Nat) :=
  WorkerTurn.install w (cursor w.ctrl.saved (tick+31) (body.inside 4)) (after w x t)

theorem limit (h : Layout p g body sp b x y w)
    (s : State p g x y t bs index n) (last : ¬ n < 1000000) (room : tick+54 ≤ b.steps) :
    State p g x y (EchoStart.guarded t n) bs index n ∧
    Before p g b 4 (Exit.nextRound w x body t tick)
      (Finish.start w x body (EchoStart.guarded t n) (tick+27)) := by
  have step := gate h s room
  rw [branch,if_neg last] at step
  refine ⟨s.guarded h.point,step,h.point.receive.worker,rfl,rfl,fun _ _ => rfl,?_⟩
  change 4 + (10 * (b.steps - (tick+27)) + (3 + (w.ctrl.saved.map Raw.bill).sum) + 1) ≤
    10 * (b.steps - (tick+25)) + (5 + (w.ctrl.saved.map Raw.bill).sum) + 1
  omega

theorem capacity (h : Layout p g body sp b x y w)
    (s : State p g x y t bs 4096 n) (more : n < 1000000) (room : tick+54 ≤ b.steps) :
    State p g x y (EchoStart.tested t 4096 n) bs 4096 (n+1) ∧
    Before p g b 9 (Exit.nextRound w x body t tick)
      (Finish.start w x body (EchoStart.tested t 4096 n) (tick+32)) := by
  have first := gate h s room
  rw [branch,if_pos more] at first
  obtain ⟨line,next⟩ := advance h s more room
  let data := after w x (EchoStart.tested t 4096 n)
  have jump : Segment p g b 1 (cursor w.ctrl.saved (tick+31) (testing body 4096))
      data (cursor w.ctrl.saved (tick+32) body.outside) data := by
    rw [testing,if_pos rfl]
    exact instruction (pc := 9) (sp := body.loop.breakSpan) (k := .Break 0)
      rfl (by decide) (by omega) (h.during next.fit _ _)
      (EchoReceive.ordinary h.who rfl (show Raw.Full.perform g (EchoStart.tested t 4096 n)
        (.Break 0) = .ok {data := EchoStart.tested t 4096 n} from rfl)) rfl ⟨rfl,rfl⟩
  refine ⟨next,first.chain (line.chain jump),h.point.receive.worker,rfl,rfl,fun _ _ => rfl,?_⟩
  change 9 + (10 * (b.steps - (tick+32)) + (3 + (w.ctrl.saved.map Raw.bill).sum) + 1) ≤
    10 * (b.steps - (tick+25)) + (5 + (w.ctrl.saved.map Raw.bill).sum) + 1
  omega

theorem space (h : Layout p g body sp b x y w)
    (s : State p g x y t bs index n) (more : n < 1000000) (less : index < 4096)
    (room : tick+54 ≤ b.steps) :
    State p g x y (EchoStart.tested t index n) bs index (n+1) ∧
    Before p g b 9 (Exit.nextRound w x body t tick)
      (atRead w x body (EchoStart.tested t index n) tick) := by
  have first := gate h s room
  rw [branch,if_pos more] at first
  obtain ⟨line,next⟩ := advance h s more room
  let data := after w x (EchoStart.tested t index n)
  have skip : Segment p g b 1 (cursor w.ctrl.saved (tick+31) (testing body index))
      data (cursor w.ctrl.saved (tick+31) (body.inside 4)) data := by
    rw [testing,if_neg (Nat.ne_of_lt less)]
    exact step (a := {}) (h.during next.fit _ _) (by change tick+31 < b.steps;omega)
      (by change 0 < (47 : Nat);decide) rfl ⟨rfl,rfl⟩
  refine ⟨next,first.chain (line.chain skip),h.point.receive.worker,rfl,rfl,fun _ _ => rfl,?_⟩
  change 9 + (10 * (b.steps - (tick+31)) + (9 + (w.ctrl.saved.map Raw.bill).sum) + 1) ≤
    10 * (b.steps - (tick+25)) + (5 + (w.ctrl.saved.map Raw.bill).sum) + 1
  omega

#print axioms limit
#print axioms capacity
#print axioms space
end Rounds
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
