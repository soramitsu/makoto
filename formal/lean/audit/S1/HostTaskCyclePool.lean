import HostTaskCycleDriver

/-! A round starts with the live parent at a checked copy. The
    arithmetic stamp must agree with the real fresh cursor. Only
    the scheduler can issue a worker id, and a denial consumes no id. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Mutex (Start generic)
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {p : Schema.Program} {f : Func} {b big : Raw.Budget}
    {q u w : Start} {m : Driver emptyObs} {o : Heap.Oracle}
    {j : Post.Task} {stop final : Post.Config} {ops : List Nat}

open Worker.Joint.Single (cells)

open Again
namespace Cycle
variable {x : Int} {c t : Start} {worker : Raw.Budget} {r : Mutex.Table}

variable {s : Stamp} {yes : Bool} {misses : Nat}
    {v : Start} {a : Mutex.Table}

structure Ready (r : Mutex.Table) (q : Start) (s : Stamp) : Prop where
  live : r.tasks.read 1 = some (.live 10 q)
  stamp : atCopy q = some s
  separate : Separate q
  aligned : r.tasks.next = s.fresh
  unused : ∀ i, r.tasks.next ≤ i → r.tasks.read i = none

theorem Ready.fresh (h : Ready r q s) : 1 < r.tasks.next := by
  rw [h.aligned,Stamp.fresh]
  omega

def openCopy (q : Start) : Bool :=
  (q.aux 1).isNone && decide (69 < q.ctrl.ticks) && spent Raw.machine root.budget q.ctrl

def openReply (q : Start) := openCopy q && !sharedCopy q && atPC q == 55

def parent (s : Stamp) (u : Start) (yes : Bool) := Mutex.Accept.back u (s.chosen yes)

structure Exchange (p : Schema.Program) (b : Raw.Budget)
    (q : Start) (s : Stamp) (yes : Bool) (u c v : Start) : Prop where
  continued : openCopy q = true
  sent : launch p b q = some (s,u,c)
  active : openReply (parent s u yes) = true
  answered : consume p b (parent s u yes) = some (s,yes,v)

theorem Exchange.issued (h : Exchange p b q s yes u c v) (home : Ready r q s) :
    let m := driver p o b worker
    let t := resultPool r u c yes
    Tasks.Step m (.running r) (.running t) ∧
    t.tasks.read 1 = some (.live 10 (parent s u yes)) ∧
    t.tasks.next = (if yes then r.tasks.next+1 else r.tasks.next) ∧
    t.tasks.read r.tasks.next = (if yes then some (.live 14 c) else none) ∧
    ∀ i, i ≠ 1 → i ≠ r.tasks.next → t.tasks.read i = r.tasks.read i := by
  intro m t
  have copy := (copyFrame home.stamp home.separate).2.2.2.2.1
  have dispatch : m.dispatch q = .spawn 14 c (Mutex.Accept.back u) := by
    apply taken
    have valid := h.continued
    unfold openCopy at valid
    simp only [extra,valid,copy,h.sent,guard]
    rfl
  have step : Tasks.Step m (.running r) (.running t) := by
    apply Tasks.Step.schedule home.live
    rw [dispatch]
    cases yes
    · exact .spawnNo
    · exact .spawnYes
  have ne := Nat.ne_of_lt home.fresh
  refine ⟨step,?_⟩
  have fresh := home.unused _ (Nat.le_refl _)
  cases yes <;>
    simp [t,resultPool,Tasks.Rights.fork,Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.put,
      ne,ne.symm,fresh,parent,Stamp.chosen,← home.aligned]
  all_goals intro i a b; simp [a,b]

theorem Exchange.arrived (h : Exchange p b q s yes u c v) (home : Ready r q s)
    (misses : Nat) :
    let m := driver p o b worker
    let t := resultPool r u c yes
    Tasks.Step m (.running t) (.running (t.resume 1 10 v)) ∧
    v.aux = (s.next yes misses).frame.slots ∧
    (∀ i, s.chosen yes = some i →
      HostSpawn.permits (Post.working (parent s u yes) (s.chosen yes)) (.worker i 14)) ∧
    (∀ i tag, ¬ HostSpawn.permits (s.next yes misses).frame (.worker i tag)) := by
  intro m t
  have active := h.active
  simp only [openReply,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at active
  have dispatch : m.dispatch (parent s u yes) = .next v := by
    apply taken
    obtain ⟨⟨ready,copy⟩,site⟩ := active
    unfold openCopy at ready
    simp only [extra,ready,copy,site,h.answered,guard]
    rfl
  have held := (launched h.sent).backTo home.separate (s.chosen yes)
  obtain ⟨_,live,_⟩ := h.issued (o := o) (worker := worker) home
  exact ⟨.schedule live (by rw [dispatch];exact .next),(consumed h.answered).released held misses⟩

#print axioms Ready.fresh
#print axioms Exchange.issued
#print axioms Exchange.arrived
end Cycle
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
