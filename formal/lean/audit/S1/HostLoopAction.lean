import HostFlowPositions
import DataGoalMeaning

/-! Operational loop transitions on the host machine. Entering a While
    statement pays one tick. Opening its head pays another on each pass.
    Guard selection, leaving a block and the back edge cost no ticks. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {p : Schema.Program} {f : Func} {i n : Nat} {spine : Raw.Spine Window}
  {l : Raw.Loop} {first : Bool} {x y : Window} {m : Calls.State} {s : Store}
  {b : Raw.Budget} {input : Calls.Oracle} {obs : Machine.Obs} {w : Effects.World}
  {I : Continue Window} {Q : Machine.Goal Window}

def loopPos (i : Nat) (l : Raw.Loop) (phase : Raw.Phase) (first : Bool)
    (n : Nat) (spine : Raw.Spine Window) : Raw.Config Window :=
  ⟨⟨i,.loop l phase first :: spine,false,false⟩,[],n⟩

theorem loopEnter {head body : Block} {cond : Schema.Operand} {invs : List Clause}
    {dec : List Spec} {hint : Bool} {site : Nat} {sp : Schema.Span}
    (idx : p.fns[i]? = some f)
    (found : machine.fetch x = some (⟨.While head cond invs dec body hint,site,sp⟩,y))
    (fresh : spent machine b (pos i x n spine) = false) (rs : Machine.Tape obs)
    (next : I (loopPos i ⟨site,head,cond,invs,dec,body⟩ .top true (n+1) (.block y::spine))
      (Calls.boot f i s b input) w) :
    localGoal p b Q I (pos i x n spine)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (pos i x n spine).live.stack) := by
  have enough : ¬ n+1 > b.steps := by have := time found fresh; omega
  have run : Machine.perform p ⟨Calls.boot f i s b input,w,rs⟩ (.While head cond invs dec body hint) =
      .ok {data := ⟨Calls.boot f i s b input,w,rs⟩} := by
    simp only [Machine.perform,Machine.marked,Bool.false_eq_true,ite_false,
      Calls.perform,Calls.boot,idx]
    rfl
  simp only [pos,effectAt,found,Machine.engine,run,localGoal,Raw.step,Raw.dispatch,Raw.fetch,Raw.locking,
    Bool.false_and,Bool.false_eq_true,ite_false,enough,Raw.plan,Raw.act]
  exact next

theorem loopTop (fresh : spent machine b (loopPos i l .top first n spine) = false)
    (rs : Machine.Tape obs)
    (next : I (pos i (machine.start l.head) (n+1) (.loop l .head false :: spine)) m w) :
    localGoal p b Q I (loopPos i l .top first n spine)
      (effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩
        (loopPos i l .top first n spine).live.stack) := by
  have enough : ¬ n+1 > b.steps := by simp [spent,loopPos] at fresh; omega
  simp only [loopPos,effectAt,localGoal,Raw.step,Raw.dispatch,Raw.phaseStep,enough,ite_false]
  exact next

theorem loopGuard (quiet : Goal.stays l.cond = true) (rs : Machine.Tape obs)
    (resume : ∀ v : Bool, Full.readOperand m.live.store l.cond = some (Full.bit v,m.live.store) →
      if v then I (pos i (machine.start l.body) n (.loop l .body false :: spine)) m w
      else I ⟨⟨i,spine,false,false⟩,[],n⟩ m w) :
    localGoal p b Q I (loopPos i l .head first n spine)
      (effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩
        (loopPos i l .head first n spine).live.stack) := by
  have unmoved : Calls.moved l.cond = [] := by
    cases cond : l.cond <;> first | rfl | rw [cond] at quiet; contradiction
  change localGoal _ _ _ _ _ (Machine.ordinary _ (Calls.branch m l.cond))
  simp only [Calls.branch,unmoved]
  cases ran : Full.branch m.live.store l.cond with
  | error e =>
    have := Full.branchInvalid ran
    subst e
    exact fun named => named.1 rfl
  | ok d =>
    simp only [Full.branch,bindOk,mustOk] at ran
    obtain ⟨⟨v,t⟩,read,step⟩ := ran
    split at step <;> try contradiction
    rename_i bit _ eq
    cases eq
    rw [pureOk] at step
    subst d
    have same := @Goal.stayed (Goal.meaning p id) _ _ _ _ quiet read
    subst t
    cases bit <;> exact resume _ read

theorem loopBack (rs : Machine.Tape obs) (next : I (loopPos i l .top false n spine) m w) :
    localGoal p b Q I (loopPos i l .body first n spine)
      (effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩
        (loopPos i l .body first n spine).live.stack) := next

theorem popWindow (empty : machine.rest x = []) (rs : Machine.Tape obs)
    (next : I ⟨⟨i,spine,false,false⟩,[],n⟩ m w) :
    localGoal p b Q I (pos i x n spine)
      (effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩
        (pos i x n spine).live.stack) := by
  have eq := machine.current x
  rw [empty,uncons] at eq
  have miss := Option.map_eq_none_iff.mp eq
  simp only [pos,effectAt,miss,localGoal,Raw.step,Raw.dispatch,Raw.fetch]
  exact next

end Makoto.S1.HostLive.StaticFlow.Sequence
