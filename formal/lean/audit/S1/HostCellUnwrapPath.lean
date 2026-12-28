import HostCellUnwrapFrame
import HostCellPublish

/-! Exact decoded branch bodies and cursor movement for both switches. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

variable {obs : Machine.Obs} {p : Schema.Program} {b : Raw.Budget} {q : Node obs}
  {k : Tasks.Kind} {ctrl : Raw.Config Raw.Window} {x : Stmt}

def yesBody (k : Tasks.Kind) (sp : Schema.Span) : Raw.Block :=
  let i := optionSlot k
  [⟨.Let (i+1) (.Use (.Move (i+2))), match k with | .mutex => 15 | .atomic => 21,sp⟩]

def refusal : StmtKind := .Return (some (.Const (.Int "2" .U8)))

def noBody (k : Tasks.Kind) (d r : Schema.Span) : Raw.Block :=
  match k with
  | .mutex => [⟨refusal,16,r⟩]
  | .atomic => [⟨.Drop ⟨12,[]⟩,22,d⟩,⟨refusal,23,r⟩]

def matchKind (k : Tasks.Kind) (a d r : Schema.Span) : StmtKind :=
  .Switch (.Move (optionSlot k)) [⟨.Bind 1 [some (optionSlot k+2)],yesBody k a⟩,⟨.None,noBody k d r⟩]

private theorem switchSyntax (ok : EchoShared.instruction x = some (switchOp k)) :
    ∃ a d r, x.kind = matchKind k a d r := by
  cases k <;> simp only [switchOp] at ok <;> unfold EchoShared.instruction at ok <;> split at ok <;> try contradiction
  all_goals
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Prod.exists,
      Option.pure_def,Option.some.injEq,EchoShared.Op.unwrap.injEq] at ok
  all_goals try contradiction
  all_goals
    obtain ⟨_,rfl,_,_,_,denial,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := ok
    subst_vars
    unfold EchoShared.denial at denial
    split at denial <;> try contradiction
    all_goals simp only [Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at denial
    all_goals try contradiction
    all_goals rcases denial with ⟨rfl,rest,rfl⟩
    all_goals try contradiction
  · rename_i r
    exact ⟨_,r,_,rfl⟩
  · obtain ⟨rfl,rfl⟩ := rest
    exact ⟨_,_,_,rfl⟩

private theorem moveSyntax (ok : EchoShared.instruction x = some (finalOp k)) :
    ∃ sp, x = ⟨.Let (optionSlot k + 3) (.Use (.Move (optionSlot k+1))),
      (match k with | .mutex => 17 | .atomic => 24),sp⟩ := by
  cases k <;> simp only [finalOp] at ok <;> unfold EchoShared.instruction at ok <;>
    split at ok <;> try contradiction
  all_goals
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Option.pure_def,Option.some.injEq,reduceCtorEq,and_false,exists_false,EchoShared.Op.move.injEq] at ok
  all_goals try contradiction
  all_goals obtain ⟨rfl,rfl,rfl⟩ := ok; exact ⟨_,rfl⟩

def continued (c : Raw.Config Raw.Window) (stack : Raw.Spine Raw.Window) (n : Nat) :
    Raw.Config Raw.Window := {c with live := {c.live with stack, waited := false},ticks := c.ticks+n}

def rest (w : Raw.Window) (tail : Raw.Spine Raw.Window) (n : Nat) : Raw.Spine Raw.Window :=
  .block {w with pc := w.pc + n} :: tail

private theorem entered {grant : Bool}
    (ok : advance p b q (switchOp k) (pick grant) = some ctrl) :
    ∃ w tail stmt a d r,
      q.ctrl.live.stack = .block w :: tail ∧ w.body[w.pc]? = some stmt ∧
      stmt.kind = matchKind k a d r ∧ q.ctrl.ticks < b.steps ∧
      ctrl = continued q.ctrl
        (.block ⟨if grant then yesBody k a else noBody k d r,0⟩ :: rest w tail 1) 1 := by
  obtain ⟨_,_,⟨w,tail,stmt,next,stack,found,matched⟩,fresh,_,rfl⟩ := stepped ok
  obtain ⟨a,d,r,form⟩ := switchSyntax matched
  simp only [Raw.machine,Raw.advance,Option.map_eq_some_iff] at found
  obtain ⟨_,read,eq⟩ := found
  cases eq
  have enough : q.ctrl.ticks < b.steps := by
    simpa [spent,stack,Raw.machine,Raw.advance,read] using fresh
  refine ⟨w,tail,stmt,a,d,r,stack,read,form,enough,?_⟩
  have run : ¬ q.ctrl.ticks+1 > b.steps := by omega
  rw [Raw.step,stack,Raw.dispatch]
  have fetch : Raw.machine.fetch w = some (stmt,{w with pc := w.pc + 1}) := by
    simp [Raw.machine,Raw.advance,read]
  rw [fetch,Raw.fetch]
  simp only [Raw.locking,form,matchKind,Bool.false_and,Bool.false_eq_true,if_false,run]
  simp only [Raw.plan,form,matchKind]
  cases grant <;> rfl

private theorem finalMove (ok : advance p b q (finalOp k) = some ctrl) :
    ∃ w tail stmt,
      q.ctrl.live.stack = .block w :: tail ∧ w.body[w.pc]? = some stmt ∧
      EchoShared.instruction stmt = some (finalOp k) ∧ q.ctrl.ticks < b.steps ∧
      ctrl = continued q.ctrl (rest w tail 1) 1 := by
  obtain ⟨_,_,⟨w,tail,stmt,next,stack,found,matched⟩,fresh,_,rfl⟩ := stepped ok
  obtain ⟨sp,rfl⟩ := moveSyntax matched
  simp only [Raw.machine,Raw.advance,Option.map_eq_some_iff] at found
  obtain ⟨stmt,read,eq⟩ := found
  cases eq
  have enough : q.ctrl.ticks < b.steps := by
    simpa [spent,stack,Raw.machine,Raw.advance,read] using fresh
  refine ⟨w,tail,_,stack,read,matched,enough,?_⟩
  have run : ¬ q.ctrl.ticks+1 > b.steps := by omega
  simp only [Raw.step,stack,Raw.dispatch,Raw.machine,Raw.advance,read,Option.map_some,Raw.fetch,
    Raw.locking,Bool.false_and,Bool.false_eq_true,if_false,run]
  rfl

private theorem bodyPop {w : Raw.Window} {tail : Raw.Spine Raw.Window} {sp : Schema.Span}
    (atBody : ctrl = continued q.ctrl (.block ⟨yesBody k sp,0⟩ :: rest w tail 1) 1)
    (ok : (Raw.step Raw.machine p b {} ctrl).status = .running) :
    (Raw.step Raw.machine p b {} (Raw.step Raw.machine p b {} ctrl).state).state =
      continued q.ctrl (rest w tail 1) 2 := by
  subst ctrl
  have run : ¬ q.ctrl.ticks+1+1 > b.steps := by
    intro early
    simp [Raw.step,continued,Raw.dispatch,yesBody,Raw.machine,Raw.advance,Raw.fetch,Raw.locking,early,
      Raw.stop] at ok
  simp only [Raw.step,Raw.dispatch,continued,yesBody,Raw.machine,Raw.advance,List.getElem?_cons_zero,
    Option.map_some,Raw.fetch,Raw.locking,Bool.false_and,Bool.false_eq_true,if_false,run]
  rfl

theorem grantCursor (ok : unwrapPath p b q k true = some ctrl) :
    ∃ w tail stmt a d r,
      q.ctrl.live.stack = .block w :: tail ∧ w.body[w.pc]? = some stmt ∧
      stmt.kind = matchKind k a d r ∧
      w.body[w.pc+1]?.bind EchoShared.instruction = some (finalOp k) ∧
      q.ctrl.ticks+3 ≤ b.steps ∧ ctrl = continued q.ctrl (rest w tail 2) 3 := by
  simp only [unwrapPath,if_true,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    beq_iff_eq] at ok
  obtain ⟨first,selected,_,running,_,_,next⟩ := ok
  obtain ⟨w,tail,stmt,a,d,r,stack,read,form,_,atBody⟩ := entered selected
  rw [bodyPop (p := p) (b := b) (k := k) (q := q) (sp := a) atBody running] at next
  obtain ⟨second,restStack,other,eq,atNext,checked,bound,finish⟩ := finalMove next
  change rest w tail 1 = .block second :: restStack at eq
  obtain ⟨fst,rfl⟩ := List.cons.inj eq
  cases fst
  change q.ctrl.ticks+2 < b.steps at bound
  refine ⟨w,_,stmt,a,d,r,stack,read,form,?_,by omega,finish⟩
  change w.body[w.pc+1]? = some other at atNext
  rw [atNext]
  exact checked

def denialCost : Tasks.Kind → Nat | .mutex => 2 | .atomic => 3

private theorem bottom {op : EchoShared.Op} {a : Raw.Advice}
    (ok : advance p b q op a = some ctrl) : q.ctrl.saved = [] := by
  simp only [advance,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,List.isEmpty_iff] at ok
  obtain ⟨_,_,_,_,_,⟨⟨⟨⟨⟨⟨⟨⟨_,saved⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := ok
  exact saved

theorem deniedCursor (ok : unwrapPath p b q k false = some ctrl) :
    (∀ f : Func, perform f (store q) refusal =
      .ok {data := store q,result := some (number 2 .U8)}) ∧
    ∃ w tail stmt a d r,
      q.ctrl.live.stack = .block w :: tail ∧ w.body[w.pc]? = some stmt ∧
      stmt.kind = matchKind k a d r ∧
      q.ctrl.ticks + denialCost k ≤ b.steps ∧
      ctrl = continued q.ctrl
        (.block ⟨noBody k d r,(noBody k d r).length⟩ :: rest w tail 1) (denialCost k) := by
  refine ⟨by intro f; cbv,?_⟩
  simp only [unwrapPath,Bool.false_eq_true,if_false,Option.bind_eq_bind,Option.bind_eq_some_iff,
    beq_iff_eq,Option.pure_def] at ok
  obtain ⟨first,selected,ok⟩ := ok
  obtain ⟨w,tail,stmt,a,d,r,stack,read,form,_,atBody⟩ := entered selected
  have alone := bottom selected
  simp only [Bool.false_eq_true,if_false] at atBody
  refine ⟨w,tail,stmt,a,d,r,stack,read,form,?_⟩
  subst first
  cases k with
  | mutex =>
    simp only [Option.bind_some,Option.bind_eq_some_iff,Calls.guarded,Option.some.injEq] at ok
    obtain ⟨_,returned,out⟩ := ok
    have run : ¬ q.ctrl.ticks+1+1 > b.steps := by
      intro early
      simp [Raw.step,continued,Raw.dispatch,noBody,refusal,Raw.machine,Raw.advance,Raw.fetch,
        Raw.locking,early,Raw.stop] at returned
    refine ⟨by exact Nat.le_of_not_lt run,?_⟩
    rw [← out]
    simp only [Raw.step,continued,Raw.dispatch,noBody,refusal,Raw.machine,Raw.advance,List.getElem?_cons_zero,
      Option.map_some,Raw.fetch,Raw.locking,Bool.false_and,Bool.false_eq_true,if_false,run,alone]
    rfl
  | atomic =>
    simp only [Option.bind_some,Option.bind_eq_some_iff,Calls.guarded,Option.some.injEq] at ok
    obtain ⟨_,running,_,returned,out⟩ := ok
    have run : ¬ q.ctrl.ticks+1+1 > b.steps := by
      intro early
      simp [Raw.step,continued,Raw.dispatch,noBody,Raw.machine,Raw.advance,Raw.fetch,
        Raw.locking,early,Raw.stop] at running
    have enough : ¬ q.ctrl.ticks+1+1+1 > b.steps := by
      intro early
      simp [Raw.step,continued,Raw.dispatch,noBody,refusal,Raw.machine,Raw.advance,Raw.fetch,
        Raw.locking,run,early,Raw.stop,Raw.act,Raw.plan,Raw.atom] at returned
    refine ⟨by exact Nat.le_of_not_lt enough,?_⟩
    rw [← out]
    simp [Raw.step,continued,Raw.dispatch,noBody,refusal,Raw.machine,Raw.advance,Raw.fetch,
      Raw.locking,run,enough,Raw.act,Raw.plan,Raw.atom,alone,denialCost,rest]

#print axioms grantCursor
#print axioms deniedCursor
end Makoto.S1.HostLive.StaticFlow.CellStep
