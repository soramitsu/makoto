import HostTypedRun

/-! A local step inside a live pool. The scheduler may report other runnable or
    parked tasks. Their existence can change a fresh lock entry, but an ordinary
    command cannot be that instruction. On return the pool runs its normal
    join, wake and selection logic. Only the completed task loses its stack. -/
namespace Makoto.S1.Cooperative.Network.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {cfg : Raw.Config C} {a : Raw.Advice} {e : Raw.Event C}

def active (s : Pool V) (others : Nat → Option (Raw.Config C)) (cfg : Raw.Config C) :
    System C V :=
  ⟨{s with spent := cfg.ticks},fun i => if i = s.current.id then some cfg else others i⟩

def finished (codes : Codes V) (s : Pool V) (others : Nat → Option (Raw.Config C))
    (v : V) (ticks : Nat) : System C V :=
  ⟨finish codes {s with spent := ticks} v,fun i => if i = s.current.id then none else others i⟩

private theorem noLock {stmt : Stmt} (cmd : decode p stmt = .ordinary) :
    Raw.locking stmt = false := by
  unfold Raw.locking
  split
  · rename_i eq
    simp only [decode,eq] at cmd
    contradiction
  · rfl

private theorem samePlan (p : Program) (a : Raw.Advice) (more : Bool) (stmt : Stmt) :
    Raw.plan p {a with moreTasks := more} stmt = Raw.plan p a stmt := by
  unfold Raw.plan Raw.atom Raw.invoke
  rfl

theorem ordinaryStep (cmd : command cur p cfg = .ordinary) (more : Bool) :
    Raw.step cur p b {a with moreTasks := more} cfg = Raw.step cur p b a cfg := by
  unfold Raw.step
  unfold command at cmd
  cases stack : cfg.live.stack with
  | nil => rfl
  | cons first tail =>
    cases first with
    | loop l phase fresh => cases phase <;> rfl
    | block code =>
      simp only [Raw.dispatch]
      cases hit : cur.fetch code with
      | none => rfl
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        simp only [stack,hit,Option.map_some,Option.getD_some] at cmd
        simp only [Raw.fetch,noLock cmd,Bool.false_and,samePlan]

variable [DecidableEq V]

private theorem activeCommit (codes : Codes V) (s : Pool V)
    (others : Nat → Option (Raw.Config C)) (v : V) (live : s.stop = .live)
    (cmd : command cur p cfg = .ordinary) (quiet : a.switches = false)
    (step : Raw.step cur p b a cfg = e) :
    tick cur p b codes (active s others cfg) (encode v a) =
      commit cur p codes (active s others cfg) (encode v a) .ordinary e := by
  let x := active s others cfg
  have hit : x.stack x.pool.current.id = some cfg := by simp [x,active]
  have ready : x.pool.stop = .live := live
  have eq : advise x.pool (encode v a) .ordinary =
      {a with moreTasks := !(liveOthers x.pool).isEmpty} := by
    simp only [advise,encode,switches,quiet]
  change tick cur p b codes x (encode v a) = _
  simp only [tick,ready,hit]
  change commit cur p codes x (encode v a) (command cur p cfg)
    (Raw.step cur p b (advise x.pool (encode v a) (command cur p cfg)) cfg) = _
  rw [cmd,eq,ordinaryStep cmd,step]

theorem activeRun (codes : Codes V) (s : Pool V)
    (others : Nat → Option (Raw.Config C)) (v : V) (live : s.stop = .live)
    (cmd : command cur p cfg = .ordinary) (quiet : a.switches = false)
    (step : Raw.step cur p b a cfg = e) (status : e.status = .running) :
    tick cur p b codes (active s others cfg) (encode v a) = active s others e.state := by
  rw [activeCommit codes s others v live cmd quiet step]
  simp only [commit,status]
  refine congrArg (System.mk _) ?_
  funext i
  by_cases h : i = s.current.id <;> simp [active,stacks,status,h]

theorem activeReturn (codes : Codes V) (s : Pool V)
    (others : Nat → Option (Raw.Config C)) (v : V) (live : s.stop = .live)
    (cmd : command cur p cfg = .ordinary) (quiet : a.switches = false)
    (step : Raw.step cur p b a cfg = e) (status : e.status = .returned) :
    tick cur p b codes (active s others cfg) (encode v a) =
      finished codes s others v e.state.ticks := by
  rw [activeCommit codes s others v live cmd quiet step]
  simp only [commit,status]
  refine congrArg (System.mk _) ?_
  funext i
  by_cases h : i = s.current.id <;> simp [active,stacks,status,h]

#print axioms ordinaryStep
#print axioms activeRun
#print axioms activeReturn
end Makoto.S1.Cooperative.Network.Typed
