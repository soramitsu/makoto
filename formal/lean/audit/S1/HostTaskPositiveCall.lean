import HostTaskPositiveSteps

/-! A checked scheduler read updates exactly slot 20. The main job
    is number one. Its metadata, clock and the other jobs are immaterial
    to this intrinsic. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q v w u : Start}
    {xs : List Nat} {n : Nat} {x : Int}

structure Current (p : Schema.Program) (b : Raw.Budget) (v w : Start) : Prop where
  before : active v = true
  after : active w = true
  site : ∃ win tail loc next, v.ctrl.live.stack = .block win :: tail ∧
    Raw.machine.fetch win = some (⟨EchoParent.currentOp,28,loc⟩,next)
  decl : ∃ g, p.fns[35]? = some g ∧ g.body = none ∧
    g.intrinsic = some (.Sync .TaskCurrent) ∧ ThreadQuestions.signature g (.Sync .TaskCurrent) = true
  free : hole v 20 = true
  room : spent Raw.machine b v.ctrl = false
  result : ∀ s : Sync.Scheduler, s.id = 1 → Sync.run s .taskCurrent = (s,.returned (.num .u64 1))
  assign : Raw.Full.assign (store v) ⟨20,[]⟩ (number 1 .U64) = some (store w)
  moved : w = Mutex.movedTo v (Raw.step Raw.machine p b {} v.ctrl).state (store w)
  running : (Raw.step Raw.machine p b {} v.ctrl).status = .running
  valid : Calls.shape p w.data.host.calls = true
  slot : (store w).locals[20]? = some (number 1 .U64)
  kept : Kept v w

theorem called (ok : identify p b v = some w) : Current p b v w := by
  simp only [identify,Sync.run,Value.num,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Calls.guarded,Option.pure_def,Option.some.injEq,Bool.and_eq_true,Bool.not_eq_true',
    beq_iff_eq] at ok
  obtain ⟨_,⟨⟨⟨⟨decl,before⟩,site⟩,free⟩,room⟩,t,put,_,run,_,⟨⟨after,shape⟩,id⟩,rfl⟩ := ok
  refine ⟨before,after,?_,?_,free,room,?_,put,rfl,run,shape,id,rfl,rfl,rfl,rfl,rfl⟩
  · unfold firstCall at site
    split at site <;> try contradiction
    rename_i win tail top
    split at site <;> try contradiction
    exact ⟨win,tail,_,_,top,by assumption⟩
  · simp only [EchoParent.current,Option.any_eq_true,Bool.and_eq_true,
      Option.isNone_iff_eq_none] at decl
    obtain ⟨g,found,⟨body,sync⟩,sign⟩ := decl
    split at sync <;> try contradiction
    exact ⟨g,found,body,by assumption,sign⟩
  · intro s h
    simp [Sync.run,h]

theorem Current.other (h : Current p b v w) (i : Nat) (ne : i ≠ 20) :
    (store w).locals[i]? = (store v).locals[i]? := by
  have run := h.assign
  simp only [Raw.Full.assign,Store.replace,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at run
  obtain ⟨⟨_,_,_⟩,_,_,_,_,_,_,_,eq⟩ := run
  rw [← eq]
  exact List.getElem?_set_ne (Ne.symm ne)

#print axioms called
#print axioms Current.other

end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
