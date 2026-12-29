import HostTaskClockShort

/-! A constructor or publication selected at its deadline is checked
    against one further tick. The action is still a scheduler fault. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

variable {a : HostBox.Request emptyObs} {b : Raw.Budget} {x : Wrap}
    {j : Site} {f g : Func}

theorem sameFid (ok : caller p b q j = some (f,g)) :
    q.ctrl.live.fid = q.data.host.calls.live.fid := by
  simp only [caller,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨_,_,_,_,_,⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,who⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := ok
  exact who

theorem makeFid (ok : make p b q = some d) (id : Nat) :
    (registered p b q d id).ctrl.live.fid = q.ctrl.live.fid := by
  obtain ⟨_,_,site,_⟩ := (prepared ok).source
  simp only [make,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨_,_,_,_,decl,_⟩ := ok
  exact site.active.trans (sameFid decl).symm

theorem wrapFid (ok : wrapper p b q = some x) (o : Heap.Oracle) :
    (result p b q x o).ctrl.live.fid = q.ctrl.live.fid := by
  obtain ⟨_,_,_,_,site,_⟩ := (verified ok).call
  simp only [wrapper,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨_,_,_,_,decl,_⟩ := ok
  exact site.active.trans (sameFid decl).symm

theorem deadline (site : Fetched q j) (here : q.ctrl.live.fid = 10)
    (now : q.ctrl.ticks = a.budget.steps)
    (more : (wrapper p (extraTick a.budget) q).isSome = true ∨
      (make p (extraTick a.budget) q).isSome = true) (worker : Raw.Budget) :
    (checkedMachine p a worker).dispatch q = .fault .limit := by
  have noMake : make p a.budget q = none := by
    cases h : make p a.budget q with
    | none => rfl
    | some d =>
      obtain ⟨_,_,call,_⟩ := (prepared h).source
      exact False.elim ((Nat.ne_of_lt call.room) now)
  have noWrap : wrapper p a.budget q = none := by
    cases h : wrapper p a.budget q with
    | none => rfl
    | some x =>
      obtain ⟨_,_,_,_,call,_⟩ := (verified h).call
      exact False.elim ((Nat.ne_of_lt call.room) now)
  obtain ⟨_,_,_,_,top,read⟩ := site.reads
  have hit : publication p a.budget q = true := by
    simp [publication,spent,top,read,now,more]
  simp [checkedMachine,machine,driver,noMake,fallback,noWrap,checkedTail,
    classify,here,hit,Decision.action]

theorem spentMake (ok : make p b q = some d) (here : q.ctrl.live.fid = 10)
    (now : q.ctrl.ticks = a.budget.steps) (depth : b.depth = a.budget.depth)
    (worker : Raw.Budget) : (checkedMachine p a worker).dispatch q = .fault .limit := by
  obtain ⟨_,_,call,_⟩ := (prepared ok).source
  have tick : q.ctrl.ticks < (extraTick a.budget).steps := by rw [now];exact Nat.lt_succ_self _
  apply deadline call.toFetched here now (.inr ?_) worker
  rw [(sameMake call.room tick depth p d 1).1,ok]
  rfl

theorem spentWrapper (ok : wrapper p b q = some x) (here : q.ctrl.live.fid = 10)
    (now : q.ctrl.ticks = a.budget.steps) (depth : b.depth = a.budget.depth)
    (worker : Raw.Budget) : (checkedMachine p a worker).dispatch q = .fault .limit := by
  obtain ⟨_,_,_,_,call,_⟩ := (verified ok).call
  have tick : q.ctrl.ticks < (extraTick a.budget).steps := by rw [now];exact Nat.lt_succ_self _
  apply deadline call.toFetched here now (.inl ?_) worker
  rw [(sameWrapper call.room tick depth p x a.oracle).1,ok]
  rfl

#print axioms sameFid
#print axioms makeFid
#print axioms wrapFid
#print axioms deadline
#print axioms spentMake
#print axioms spentWrapper
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
