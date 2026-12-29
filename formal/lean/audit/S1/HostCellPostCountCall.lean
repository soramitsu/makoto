import HostCellPostCountBudget

/-! Retain the worker's absolute step clock and protected call frames.
    Opening the callback consumes a step and a frame. Its driver gets
    exactly the remainder, and any early step limit lifts to the worker. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.PostCount
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open Worker (IOState)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

open EchoLock.Record (Shape Word word recValue closureCode Spans)
open Buffer (up fuel callback)

def allowance (total : Raw.Budget) (q : Start) : Raw.Budget :=
  ⟨total.steps - (q.ctrl.ticks+1),total.depth - (q.ctrl.saved.length+1)⟩

variable {p : Schema.Program} {w q : Start} {body : EchoStart.Body} {sent : Nat}
    {f g : Func} {fp gp : Spans} {b total : Raw.Budget} {r s x y : Int}

theorem remaining (room : q.ctrl.ticks < total.steps)
    (depth : q.ctrl.saved.length+1 < total.depth) (body : EchoStart.Body) :
    EchoLock.Context.budget (up q body).ctrl (allowance total q) = total := by
  simp only [EchoLock.Context.budget,up,EchoLock.suspended,allowance]
  cases total
  simp only [Raw.Budget.mk.injEq] at *
  constructor <;> omega

theorem spentLock (h : Ready p body w sent q) (steps : total.steps ≤ q.ctrl.ticks) :
    (Raw.step Raw.machine p total {} q.ctrl).status = .abort .steps := by
  obtain ⟨stmt,site,_⟩ := h.captured
  exact (exhausted rfl).mp (by simp [spent,h.top,site,steps])

theorem shallowLock (h : Ready p body w sent q) (room : q.ctrl.ticks < total.steps)
    (depth : total.depth ≤ q.ctrl.saved.length+1) :
    (Raw.step Raw.machine p total {} q.ctrl).status = .abort .depth := by
  obtain ⟨stmt,site,captured⟩ := h.captured
  obtain ⟨g,index,_,_,code,fn⟩ := EchoLock.callback (EchoLock.captured captured).1
  have plan : Raw.plan p {} stmt = .call 13 true false code := by
    rw [(EchoLock.captured captured).2.1]
    simp [EchoLock.kind,Raw.plan,Raw.invoke,index,fn]
  have steps : ¬ q.ctrl.ticks+1 > total.steps := by omega
  simp only [Raw.step,h.top,Raw.dispatch,site,Raw.fetch,Bool.and_false,
    Bool.false_eq_true,ite_false,steps,plan,Raw.act,depth,ite_true]

theorem first (shape : Shape p f g fp gp) (depth : 2 ≤ b.depth) :
    Enough Raw.machine p b ⟨Raw.start Raw.machine 13 (closureCode fp),[],0⟩ (fuel b) := by
  refine ⟨Nat.succ_pos _,fun a run => ?_⟩
  have plan : Raw.plan p a ⟨EchoLock.Record.callKind,0,fp 0⟩ =
      (if a.failed then .fault .leaf else .call 16 false a.folded (EchoLock.Record.code gp)) := by
    simp [Raw.plan,EchoLock.Record.callKind,Raw.invoke,shape.helper,shape.helperCode]
  have never : Raw.locking ⟨EchoLock.Record.callKind,0,fp 0⟩ = false := rfl
  have fresh : ¬ 0 + 1 ≥ b.depth := by omega
  simp only [Raw.start,Raw.step,Raw.dispatch,Raw.machine,Raw.advance,closureCode,
    List.getElem?_cons_zero,Option.map_some,Raw.fetch,Raw.act,plan,
    List.length_nil,fresh,if_false,never,Bool.false_and,Bool.false_eq_true] at run ⊢
  by_cases steps : 0 + 1 > b.steps
  · simp [steps,Raw.stop] at run
  rw [if_neg steps] at run ⊢
  cases failed : a.failed <;> simp only [failed,if_true,Bool.false_eq_true,if_false,
    Raw.stop] at run ⊢
  · simp [Raw.rank,Raw.charge,Raw.bill,Raw.cost,fuel]
    omega
  · contradiction

def start (code : Raw.Block) : Config := ⟨Raw.start Raw.machine 13 code,[],0⟩

theorem constrained (shape : Shape p f g fp gp)
    (hr : Word r) (hs : Word s) (hx : Word x) (hy : Word y) (depth : 2 ≤ b.depth) :
    let result := Calls.enter p 13 [EchoLock.stats r s,word x,word y] b (fuel b)
    (∃ o, result = .success o ∧ o.value = Raw.Full.unit ∧
      o.memory.live.store.locals[0]? = some (recValue r s x y)) ∨
    (b.steps < 26 ∧ ∃ o,
      Calls.enter p 13 [EchoLock.stats r s,word x,word y] ⟨max 26 b.steps,b.depth⟩
        (fuel b + 26) = .success o ∧
      Cut Raw.machine p b (start (closureCode fp)) o.choices result .limit) := by
  let d : Raw.Budget := ⟨max 26 b.steps,b.depth⟩
  have raised : b.steps ≤ d.steps := Nat.le_max_right _ _
  have large : 26 ≤ d.steps := Nat.le_max_left _ _
  obtain ⟨o,ran,ret,slot⟩ := EchoLock.Record.window (b := d) (n := fuel b + 26)
    shape hr hs hx hy depth large (by omega)
  obtain ⟨f',c,s',⟨_,fn,called,src,prepared⟩,did⟩ := Calls.opened ran
  have enter : Calls.Begins p 13 [EchoLock.stats r s,word x,word y] b f' c s' :=
    ⟨by omega,fn,called,src,prepared⟩
  have actual : Raw.beginAt Raw.machine p 13 = some (start (closureCode fp)) := by
    simp [Raw.beginAt,shape.root,shape.rootCode,start]
  rw [actual] at called
  cases called
  dsimp only
  rw [Calls.starts enter]
  rcases shorten raised rfl (first shape depth) did with done|cut
  · exact .inl ⟨o,done,ret,slot⟩
  · by_cases enough : 26 ≤ b.steps
    · obtain ⟨o',ran',_⟩ := EchoLock.Record.window (b := b) (n := fuel b)
        shape hr hs hx hy depth enough (by unfold fuel; omega)
      rw [Calls.starts enter] at ran'
      obtain ⟨_,_,_,_,_,_,bad⟩ := cut
      cases ran'.symm.trans bad
    · exact .inr ⟨by omega,o,ran,cut⟩

theorem running {c z : Config} {xs : List Raw.Advice}
    (ran : Raw.run Raw.machine p b c xs = (.running,z)) (parent : Config) :
    Raw.run Raw.machine p (EchoLock.Context.budget parent b) (EchoLock.Context.lift parent c) xs =
      (.running,EchoLock.Context.lift parent z) := by
  induction xs generalizing c with
  | nil => cases ran; rfl
  | cons a xs ih =>
    rw [Raw.run] at ran ⊢
    rw [EchoLock.Context.step]
    cases status : (Raw.step Raw.machine p b a c).status <;>
      simp only [EchoLock.Context.event,status,Raw.continuing,Bool.false_eq_true,
        if_true,if_false] at ran ⊢ <;> first | exact ih ran | cases ran

#print axioms remaining
#print axioms spentLock
#print axioms shallowLock
#print axioms first
#print axioms constrained
#print axioms running
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.PostCount
