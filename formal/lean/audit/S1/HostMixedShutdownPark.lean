import HostMixedShutdownChoice

/-! The task switch and the exact path back through the true loop test. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
open Mutex.Accept
open Listener.Positive
open EchoReceive (putOther numberLive numberFree bitLive bitFree)
variable {p : Schema.Program} {f : Schema.Func} {body : Raw.Block} {fd x : Int}
    {cap total n i : Nat} {b : Raw.Budget} {s : Store} {v w a : Mutex.Start}

variable {z : Spans}

theorem delayStep (src : Layout p f body z) (paid : n < b.steps) :
    let c := atPC body z 3 n
    spent Raw.machine b c = false ∧
      Raw.step Raw.machine p b {switches := true} c =
        ⟨.yield,.switched,atPC body z 4 (n+1)⟩ := by
  have delay := src.delay
  simp only [Listener.Positive.declaration,Bool.and_eq_true,Option.any_eq_true,
    Option.isNone_iff_eq_none] at delay
  obtain ⟨_,fn,⟨bodyless,_⟩,_⟩ := delay.2
  have fetch : Raw.machine.fetch ⟨code z,3⟩ = some
      (⟨.Call (some 48) (.Fn 37) [.Value (.Const (.Int "18446744073709551615" .U64))] [],
        72,z.park⟩,⟨code z,4⟩) := rfl
  simp only [Raw.step,atPC,cursor,Raw.dispatch,fetch,Raw.fetch,spent,show ¬ b.steps ≤ n by omega,
    show ¬ n+1 > b.steps by omega,decide_false,ite_false,Raw.locking,
    Bool.false_and,Bool.false_eq_true,Raw.plan,Raw.invoke,fn,bodyless]
  exact ⟨rfl,rfl⟩

theorem Choice.park (h : Choice p f body z v fd cap total false) (src : Layout p f body z)
    (time : v.ctrl.ticks < b.steps) :
    Listener.Positive.park p b v = some (atPC body z 4 (v.ctrl.ticks+1)) := by
  have room : spent Raw.machine b v.ctrl = false := by
    rw [h.ctrl]; exact (delayStep src time).1
  have event : Listener.Positive.yieldAt p b v =
      ⟨.yield,.switched,atPC body z 4 (v.ctrl.ticks+1)⟩ := by
    rw [Listener.Positive.yieldAt,h.ctrl]; exact (delayStep src time).2
  simp [Listener.Positive.park,h.selected,src.delay,h.writable src.result (by decide),
    room,event,atPC,cursor,guard]

open Listener.Configured.Discovery (Lead)

theorem repeatSteps (base : Frame p f a) (data : Count p f s fd cap total)
    (body : Raw.Block) (z : Spans) (paid : n < b.steps) :
    Listener.Positive.steps b p f [0,67,67,0,67] (Mutex.movedTo a (atPC body z 5 n) s) =
      some (Mutex.movedTo a (atPC body z 0 (n+1)) s) := by
  let top := state n [.loop (loop z) .top false,.block ⟨body,25⟩]
  let k : Raw.Spine Raw.Window := [.loop (loop z) .head false,.block ⟨body,25⟩]
  let w := cursor [] 0 k (n+1)
  let v := state (n+1) k
  let node := fun c => Mutex.movedTo a c s
  have pop : Lead p b f [0] (node (atPC body z 5 n)) (node (state n (rest body z))) :=
    quiet (ad := {}) base data.toLocal rfl rfl rfl rfl rfl rfl rfl rfl
  have back : Lead p b f [67] (node (state n (rest body z))) (node top) :=
    quiet (ad := {}) base data.toLocal rfl rfl rfl rfl rfl rfl rfl rfl
  have enter : Lead p b f [67] (node top) (node w) := by
    refine quiet (ad := {}) base data.toLocal rfl rfl rfl ?_ rfl ?_ ?_ rfl
    · simp [spent,top,state,paid]
    all_goals
      simp only [Raw.step,top,state,Raw.dispatch,Raw.phaseStep,show ¬n+1 > b.steps by omega,if_false]
      rfl
  have empty : Lead p b f [0] (node w) (node v) :=
    quiet (ad := {}) base data.toLocal rfl rfl rfl rfl rfl rfl rfl rfl
  have check : Lead p b f [67] (node v) (node (atPC body z 0 (n+1))) :=
    quiet (ad := {condition := true}) base data.toLocal rfl rfl rfl rfl rfl rfl rfl rfl
  exact (silentPrefix pop rfl _).trans ((silentPrefix back rfl _).trans
    ((silentPrefix enter rfl _).trans
      ((silentPrefix empty rfl _).trans (silentPrefix check rfl []))))

#print axioms Choice.park
#print axioms repeatSteps
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
