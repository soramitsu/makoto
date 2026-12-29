import HostCellBufferCapture

/-! Capture the shared arguments in the active worker. Resolve the
    mutex value at firing time. The callback receives exactly the time
    and stack space left after the lock instruction. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Buffer
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def fuel (b : Raw.Budget) := 10*b.steps + 1

def callback (p : Schema.Program) (b : Raw.Budget) (req : EchoLock.Request)
    (old : EchoLock.V) : Except Raw.Full.Fault (EchoLock.V × EchoLock.V) :=
  match Calls.enter p 13 (EchoLock.arguments req old) b (fuel b) with
  | .rejected why _ _ => .error why
  | .success out =>
    match out.memory.live.store.locals[0]? with
    | none => .error .invalid
    | some after => .ok (after,out.value)

def call (p : Schema.Program) (b : Raw.Budget) (req : EchoLock.Request)
    (up : Start) : Tasks.Lock Start EchoLock.V Raw.Full.Fault where
  body old _ out := callback p b req old = out
  requires old := EchoLock.statsValue old = true
  ensures old new result := ∃ o, EchoLock.Evidence p b (fuel b) req old new result o
  resume _ := up

def lock (p : Schema.Program) (q : Start) : Act := Id.run do
  if spent Raw.machine root.budget q.ctrl then return .fault .limit
  let .block win :: tail := q.ctrl.live.stack | return .fault .invalid
  let some (stmt,continuation) := Raw.machine.fetch win | return .fault .invalid
  let some req := EchoLock.capture p stmt (handles q) | return .fault .invalid
  let up := {q with ctrl := EchoLock.suspended q.ctrl continuation tail}
  return .withLock req.id 2 (call p (residual q.ctrl) req up)

variable {p : Schema.Program} {w v q : Start} {b : EchoStart.Body}
    {stmt : Stmt} {old : EchoLock.V} {a : Table} {h : Mutex.Machine}

theorem denied (ok : check p = true) (atLock : AtLock p w v b stmt q)
    (valid : EchoLock.statsValue old = true) :
    (∀ n, Calls.enter p 13 (EchoLock.arguments (request w) old) (residual q.ctrl) (n+1) =
      .rejected .limit 0 1) ∧
    callback p (residual q.ctrl) (request w) old = .error .limit := by
  obtain ⟨f,g,fp,gp,shape⟩ := EchoLock.Record.structural
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have depth : (residual q.ctrl).depth = 1 := by rw [residual,atLock.below]; rfl
  obtain ⟨x,y,got,put,hx,hy⟩ := EchoLock.Record.numbers atLock.captured
  have fail (n : Nat) : Calls.enter p 13 (EchoLock.arguments (request w) old)
      (residual q.ctrl) (n+1) = .rejected .limit 0 1 := by
    rw [EchoLock.arguments,got,put]
    unfold EchoLock.statsValue at valid
    split at valid <;> try contradiction
    obtain ⟨⟨hr,hs⟩,_⟩ := by simpa only [Bool.and_eq_true] using valid
    exact rejected shape hr hs hx hy depth
  exact ⟨fail,by rw [callback,fuel,fail]⟩

def tail (b : EchoStart.Body) : Raw.Spine Raw.Window :=
  .loop b.loop.raw .body false :: b.outside

def up (q : Start) (b : EchoStart.Body) :=
  {q with ctrl := EchoLock.suspended q.ctrl ⟨b.loop.body,17⟩ (tail b)}

theorem acquired (atLock : AtLock p w v b stmt q) (room : q.ctrl.ticks < 64) :
    lock p q = .withLock 1 2 (call p (residual q.ctrl) (request w) (up q b)) ∧
    EchoLock.Context.budget (up q b).ctrl (residual q.ctrl) = root.budget ∧
    ∃ code, Raw.beginAt Raw.machine p 13 = some ⟨Raw.start Raw.machine 13 code,[],0⟩ ∧
      Raw.step Raw.machine p root.budget {} q.ctrl =
        ⟨.call,.running,EchoLock.child (up q b).ctrl code⟩ := by
  have top : q.ctrl.live.stack = .block ⟨b.loop.body,16⟩ :: tail b := by rw [atLock.state]; rfl
  have free : spent Raw.machine root.budget q.ctrl = false := by
    simp [spent,top,atLock.site,root,room]
  have depth : q.ctrl.saved.length + 1 < root.budget.depth := by rw [atLock.below]; decide
  refine ⟨?_,(remaining atLock.below room _ _).2,
    EchoLock.acquire atLock.captured top atLock.site room depth⟩
  simp only [lock,free,Bool.false_eq_true,if_false,top,atLock.site,atLock.captured]
  rfl

theorem firing (ok : check p = true) (atLock : AtLock p w v b stmt q)
    (found : a.cells.read 1 = some ⟨.mutex,2,old⟩)
    (valid : EchoLock.statsValue old = true) (h : Mutex.Machine) :
    ∀ out, Tasks.Fire h a 2 14 (lock p q) out ↔ out = .fault .limit := by
  intro out
  by_cases room : q.ctrl.ticks < 64
  · rw [(acquired atLock room).1]
    have fail := (denied ok atLock valid).2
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
      have top : q.ctrl.live.stack = .block ⟨b.loop.body,16⟩ :: tail b := by rw [atLock.state]; rfl
      simp [spent,root,top,atLock.site,Nat.le_of_not_lt room]
    have stop : lock p q = .fault .limit := by simp [lock,full]
    rw [stop]
    constructor
    · intro fire; cases fire; rfl
    · rintro rfl; exact .fault

#print axioms denied
#print axioms acquired
#print axioms firing
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Buffer
