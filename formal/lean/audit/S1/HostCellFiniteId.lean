import HostCellFiniteCurrent

/-! The bounded parent takes the task-current branch. Read the scheduler
    result at the actual Core call and write it into its destination.
    Neither the host tape nor the allocation oracle is consulted. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def scheduler : Sync.Scheduler := ⟨.linuxWindows,0,1,{},fun _ => none⟩

def identify (p : Schema.Program) (sch : Sync.Scheduler) (q : Start) : Option Start := do
  guard (EchoParent.current p && q.ctrl.live.fid == 10 && !spent Raw.machine budget q.ctrl)
  let .block w :: _ := q.ctrl.live.stack | none
  let some (⟨.Call (some 20) (.Fn 35) [] [],28,_⟩,_) := Raw.machine.fetch w | none
  let (_, .returned (.num .u64 i)) := Sync.run sch .taskCurrent | none
  let t ← Raw.Full.assign (store q) ⟨20,[]⟩ (number i .U64)
  let e := Raw.step Raw.machine p budget {} q.ctrl
  guard (e.status == .running)
  return Mutex.movedTo q e.state t

def after (q : Start) (sch : Sync.Scheduler) (p : Schema.Program) :=
  Mutex.movedTo q (Raw.step Raw.machine p budget {} q.ctrl).state
    (EchoReceive.put (store q) 20 (number sch.id.val .U64))

variable {p : Schema.Program} {f : Func} {q : Start}

theorem Current.callStep (h : Current p f q) :
    spent Raw.machine budget q.ctrl = false ∧
    (Raw.step Raw.machine p budget {} q.ctrl).status = .running ∧
    (Raw.step Raw.machine p budget {} q.ctrl).state.ticks = 87 := by
  obtain ⟨w,k,loc,n,stack,found⟩ := h.site
  have valid := h.task
  simp only [EchoParent.current,Option.any_eq_true,Bool.and_eq_true,Option.isNone_iff_eq_none] at valid
  obtain ⟨g,fn,⟨body,_⟩,_⟩ := valid
  simp [spent,Raw.step,stack,Raw.dispatch,found,Raw.fetch,EchoParent.currentOp,
    Raw.locking,h.tick,budget,Raw.plan,Raw.invoke,fn,body,Raw.act]

theorem Current.identity (h : Current p f q) (sch : Sync.Scheduler) :
    let t := after q sch p
    Sync.run sch .taskCurrent = (sch,.returned (.num .u64 sch.id.val)) ∧
    identify p sch q = some t ∧
    Raw.Full.assign (store q) ⟨20,[]⟩ (number sch.id.val .U64) = some (store t) ∧
    (store t).locals[20]? = some (number sch.id.val .U64) ∧
    (∀ i, i ≠ 20 → (store t).locals[i]? = (store q).locals[i]?) ∧
    t.ctrl.ticks = 87 ∧ t.data.host.world = q.data.host.world ∧
    t.data.host.tape = q.data.host.tape ∧ t.data.next = q.data.next ∧
    t.data.stock = q.data.stock ∧ t.aux = fixed ∧ Separate t := by
  intro t
  obtain ⟨w,k,loc,n,stack,found⟩ := h.site
  have move := h.callStep
  have assigned : Raw.Full.assign (store q) ⟨20,[]⟩ (number sch.id.val .U64) = some (store t) :=
    h.config.toClean.set (by decide) (EchoReceive.numberLive ..)
  have other : ∀ i, i ≠ 20 → (store t).locals[i]? = (store q).locals[i]? :=
    fun _ ne => EchoReceive.putOther (Ne.symm ne)
  refine ⟨rfl,?_,assigned,h.config.toClean.atSlot (by decide) _,other,move.2.2,
    rfl,rfl,rfl,rfl,h.frame,?_⟩
  · simp only [identify,h.task,h.active,move.1,move.2.1,stack,found,EchoParent.currentOp,
      Sync.run,Value.num,assigned,beq_self_eq_true,Bool.not_false,Bool.and_self,guard,if_true,pure,
      Option.bind_eq_bind,Option.bind_some]
    rfl
  · intro i live
    have held : (q.aux i).isSome = true := live
    by_cases eq : i = 20
    · rw [eq,h.frame] at held; contradiction
    · rw [other i eq]
      exact h.separate i held

#print axioms Current.callStep
#print axioms Current.identity
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
