import HostCellPostCountReady

/-! On the scheduler's original allowance the live lock either finds
    no remaining steps, or opens the callback with just one frame.
    Its first instruction cannot enter helper 16. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.PostCount
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open Worker (IOState)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

open Buffer (tail up lock call callback residual remaining fuel rejected handles)

variable {p : Schema.Program} {w v q : Start} {b : EchoStart.Body}
    {sent : Nat} {old : EchoLock.V} {a : Table} {h : Mutex.Machine}

theorem denied (atLock : Ready p b w sent q)
    (valid : EchoLock.statsValue old = true) :
    (∀ n, Calls.enter p 13 (EchoLock.arguments (request w sent) old) (residual q.ctrl) (n+1) =
      .rejected .limit 0 1) ∧
    callback p (residual q.ctrl) (request w sent) old = .error .limit := by
  obtain ⟨f,g,fp,gp,shape⟩ := EchoLock.Record.structural
    atLock.recognized
  have depth : (residual q.ctrl).depth = 1 := by rw [residual,atLock.below]; rfl
  obtain ⟨stmt,_,captured⟩ := atLock.captured
  obtain ⟨x,y,got,put,hx,hy⟩ := EchoLock.Record.numbers captured
  have fail (n : Nat) : Calls.enter p 13 (EchoLock.arguments (request w sent) old)
      (residual q.ctrl) (n+1) = .rejected .limit 0 1 := by
    rw [EchoLock.arguments,got,put]
    unfold EchoLock.statsValue at valid
    split at valid <;> try contradiction
    obtain ⟨⟨hr,hs⟩,_⟩ := by simpa only [Bool.and_eq_true] using valid
    exact rejected shape hr hs hx hy depth
  exact ⟨fail,by rw [callback,fuel,fail]⟩

theorem acquired (atLock : Ready p b w sent q) (room : q.ctrl.ticks < 64) :
    lock p q = .withLock 1 2 (call p (residual q.ctrl) (request w sent) (up q b)) ∧
    EchoLock.Context.budget (up q b).ctrl (residual q.ctrl) = root.budget ∧
    ∃ code, Raw.beginAt Raw.machine p 13 = some ⟨Raw.start Raw.machine 13 code,[],0⟩ ∧
      Raw.step Raw.machine p root.budget {} q.ctrl =
        ⟨.call,.running,EchoLock.child (up q b).ctrl code⟩ := by
  obtain ⟨stmt,site,captured⟩ := atLock.captured
  have top := atLock.top
  have free : spent Raw.machine root.budget q.ctrl = false := by
    simp [spent,top,site,root,room]
  have depth : q.ctrl.saved.length + 1 < root.budget.depth := by rw [atLock.below]; decide
  refine ⟨?_,(remaining atLock.below room _ _).2,
    EchoLock.acquire captured top site room depth⟩
  simp only [lock,free,Bool.false_eq_true,if_false,top,site,captured]
  rfl

theorem firing (atLock : Ready p b w sent q)
    (found : a.cells.read 1 = some ⟨.mutex,2,old⟩)
    (valid : EchoLock.statsValue old = true) (h : Mutex.Machine) :
    ∀ out, Tasks.Fire h a 2 14 (lock p q) out ↔ out = .fault .limit := by
  intro out
  by_cases room : q.ctrl.ticks < 64
  · rw [(acquired atLock room).1]
    have fail := (denied atLock valid).2
    constructor
    · intro fire
      cases fire with
      | withLock read ran =>
        rw [found] at read
        cases read
        unfold call at ran
        simp only [fail] at ran
        contradiction
      | lockFault read ran =>
        rw [found] at read
        cases read
        unfold call at ran
        simp only [fail,Except.error.injEq] at ran
        rw [← ran]
    · rintro rfl
      exact .lockFault (oracle := fun _ => true) found fail
  · have full : spent Raw.machine root.budget q.ctrl = true := by
      obtain ⟨stmt,site,_⟩ := atLock.captured
      have top := atLock.top
      simp [spent,root,top,site,Nat.le_of_not_lt room]
    have stop : lock p q = .fault .limit := by simp [lock,full]
    rw [stop]
    constructor
    · intro fire; cases fire; rfl
    · rintro rfl; exact .fault

theorem failure (atLock : Ready p b w sent v)
    (room : v.ctrl.ticks < 64) :
    ∃ code, Raw.step Raw.machine p root.budget {} v.ctrl =
        ⟨.call,.running,EchoLock.child (up v b).ctrl code⟩ ∧
      (Raw.step Raw.machine p root.budget {} (EchoLock.child (up v b).ctrl code)).status =
        .abort (if v.ctrl.ticks + 1 = 64 then .steps else .depth) := by
  obtain ⟨f,g,fp,gp,shape⟩ := EchoLock.Record.structural
    atLock.recognized
  obtain ⟨_,_,body,entry,call⟩ := acquired atLock room
  simp [Raw.beginAt,shape.root,shape.rootCode,Raw.start,Raw.machine] at entry
  subst body
  refine ⟨_,call,?_⟩
  have plan : Raw.plan p {} ⟨EchoLock.Record.callKind,0,fp 0⟩ =
      .call 16 false false (EchoLock.Record.code gp) := by
    simp [Raw.plan,EchoLock.Record.callKind,Raw.invoke,shape.helper,shape.helperCode]
  simp only [EchoLock.child,up,EchoLock.suspended,Raw.start,Raw.step,Raw.dispatch,
    Raw.machine,Raw.advance,EchoLock.Record.closureCode,List.getElem?_cons_zero,
    Option.map_some,Raw.fetch,Bool.and_false,Bool.false_eq_true,if_false,root,plan,
    Raw.act,List.length_cons,atLock.below]
  split
  · rw [if_pos (by omega)]
    rfl
  · rw [if_neg (by omega : v.ctrl.ticks + 1 ≠ 64)]
    rfl

#print axioms denied
#print axioms acquired
#print axioms firing
#print axioms failure
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.PostCount
