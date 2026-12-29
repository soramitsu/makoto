import HostCellApproach

/-! Follow the five actual parent instructions through spawn. The two
    clones produce live temporary slots only until argument evaluation.
    The ordinary store is unchanged across this sequence. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def route (p : Schema.Program) (b : Raw.Budget) :
    Start → List EchoShared.Op → Option Start
  | q,[] => some q
  | q,op::rest => do
    let ctrl ← advance p b q op
    route p b {q with ctrl} rest

inductive Visits (p : Schema.Program) (b : Raw.Budget) :
    Start → List EchoShared.Op → Start → Prop where
  | nil (q) : Visits p b q [] q
  | cons {q : Start} {op ops w k stmt next last}
      (stack : q.ctrl.live.stack = .block w :: k)
      (atSite : Raw.machine.fetch w = some (stmt,next))
      (code : EchoShared.instruction stmt = some op)
      (within : spent Raw.machine b q.ctrl = false)
      (ran : (Raw.step Raw.machine p b {} q.ctrl).status = .running)
      (tail : Visits p b {q with ctrl := (Raw.step Raw.machine p b {} q.ctrl).state} ops last) :
      Visits p b q (op::ops) last

variable {p : Schema.Program} {b : Raw.Budget} {q z : Start} {ops : List EchoShared.Op}

theorem visited (ok : route p b q ops = some z) :
    Visits p b q ops z ∧ z.data = q.data ∧ z.aux = q.aux := by
  induction ops generalizing q with
  | nil =>
    simp only [route,Option.some.injEq] at ok
    subst z; exact ⟨.nil _,rfl,rfl⟩
  | cons op ops ih =>
    simp only [route,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨ctrl,first,remaining⟩ := ok
    obtain ⟨_,_,⟨w,k,stmt,next,stack,here,code⟩,within,ran,rfl⟩ := stepped first
    obtain ⟨rest,data,slots⟩ := ih remaining
    exact ⟨.cons stack here code within ran rest,data,slots⟩

def checkPath (p : Schema.Program) (q : Start) : Option Start := do
  let z ← route p root.budget q EchoShared.launch
  guard (z.ctrl.ticks = q.ctrl.ticks + 5)
  guard (hole z 35)
  return z

def back (q : Start) (j : Option Tasks.TaskId) : Start :=
  {q with aux := setSlot q.aux 35 (some (HostSpawn.answer j))}

theorem resumed (ok : checkPath p q = some z) (separate : Separate q) (j : Option Tasks.TaskId) :
    Visits p root.budget q EchoShared.launch z ∧ z.ctrl.ticks = q.ctrl.ticks + 5 ∧
    Separate (back z j) ∧ (back z j).data = q.data ∧
    (back z j).aux 35 = some (HostSpawn.answer j) ∧
    ∀ i, i ≠ 35 → (back z j).aux i = q.aux i := by
  simp only [checkPath,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,path,_,cost,_,room,rfl⟩ := ok
  obtain ⟨steps,mem,aux⟩ := visited path
  refine ⟨steps,cost,?_,mem,rfl,fun i ne => (slot_frame _ _ ne).trans (congrFun aux _)⟩
  intro i has
  by_cases eq : i = 35
  · subst i; exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp room).1
  · simp [back,setSlot,eq,aux] at has
    simp [back,store,mem]
    exact separate i has

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
