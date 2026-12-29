import HostCellRelayWindow

/-! Identify the exact paid instruction on the first and last
    worker cursors, including the full interpreter's own limit check. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Budget
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b d : Raw.Budget}
    {c z : Config} {m : Mem} {a : Raw.Advice}
    {win next : Raw.Window} {tail : Raw.Spine Raw.Window} {stmt : Stmt}

structure TimedOut (p : Schema.Program) (f : Func) (b : Raw.Budget) (c : Config)
    (m : Mem) (site : Nat) : Prop where
  current : place Raw.machine c.live.stack = site
  spentAt : spent Raw.machine b c = true
  raw : ∀ a, (Raw.step Raw.machine p b a c).status = .abort .steps
  full : ∀ n, drive Raw.machine Continuous.eng p f b (n+1) c m =
    .rejected .limit site (c.ticks+1)

theorem blocked (top : c.live.stack = .block win :: tail)
    (fetched : Raw.machine.fetch win = some (stmt,next)) (ordinary : Raw.locking stmt = false)
    (late : b.steps ≤ c.ticks) : TimedOut p f b c m stmt.site := by
  have current : place Raw.machine c.live.stack = stmt.site := by simp [Raw.Full.place,top,fetched]
  have time : spent Raw.machine b c = true := by simp [spent,top,fetched,late]
  refine ⟨current,time,?_,?_⟩
  · intro adv
    simp [Raw.step,top,Raw.dispatch,fetched,Raw.fetch,ordinary,
      show b.steps < c.ticks+1 by omega,Raw.stop]
  intro n
  rw [drive]
  simp only [time,if_true,current]
  rfl

theorem start {w origin child : Start} {body : EchoStart.Body} {x y : Int} {cells : EchoParent.Cells}
    (launch : Child.Dispatch p f body origin d cells x y child w)
    (low : b.steps ≤ 1) (tape : HostLive.Machine.Tape HostReserve.VC.Package.Echo.Parent.emptyObs) :
    TimedOut p f b w.ctrl (Continuous.beginWorker b w tape).data.host 0 := by
  obtain ⟨args,u,v,_,_,_,_,go,_⟩ := launch.controls
  rw [go]
  exact blocked (win := ⟨body.code,0⟩) (tail := []) (next := ⟨body.code,1⟩)
    (stmt := body.code.head (by simp [EchoStart.Body.code])) rfl rfl rfl low

theorem exit (ok : Continuous.exit p f d c m = some z) :
    c.live.fid = 14 ∧ c.saved = [] ∧ z.ticks = c.ticks+1 ∧
      (∀ b : Raw.Budget, b.depth = d.depth → z.ticks ≤ b.steps →
        Continuous.exit p f b c m = some z) ∧
      ∀ b : Raw.Budget, b.steps ≤ c.ticks →
        TimedOut p f b c m (place Raw.machine c.live.stack) := by
  unfold Continuous.exit at ok ⊢
  split at ok <;> try contradiction
  rename_i top
  split at ok <;> try contradiction
  rename_i found
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true,beq_iff_eq,
    List.isEmpty_iff] at ok
  obtain ⟨_,⟨⟨fid,no⟩,aligned⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i u adv v data
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def] at ok
  obtain ⟨_,checked,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i returned
  cases ok
  refine ⟨fid,no,?_,?_,?_⟩
  · rw [Raw.step,top,Raw.dispatch,found,Raw.fetch]
    simp only [Raw.locking,Bool.false_and,Bool.false_eq_true,if_false]
    split
    · rfl
    exact (Raw.actionCost ..).2
  · intro b depth paid
    have same := (sameStep depth (.inr returned) paid).2
    obtain ⟨⟨rfl,shape⟩,finish⟩ := checked
    simp [sameDepth depth,aligned,fid,no,guard,shape,finish,same,returned]
  intro b late
  have reached := blocked (p := p) (f := f) (m := m) top found rfl late
  rw [reached.current]
  exact reached

#print axioms blocked
#print axioms start
#print axioms exit
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Budget
