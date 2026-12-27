import HostNestedState
import HostFlowResume

/-! Local steps in a nested, value-only activation. Progress uses the
    actual stack invariant, including the suspended callers and the
    original root. The emitted control and memory retain those callers. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Nested
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {f entry : Func} {root : Origin}
  {args : List Full.Value} {spine : Raw.Spine Window}
  {saved : List (Raw.Frame Window)} {outer : List Calls.Act} {dst : Option Nat}
  {i n room : Nat} {x y : Window} {s : Store} {b : Raw.Budget}
  {w : Effects.World} {obs : Machine.Obs} {input : Calls.Oracle}
  {k : StmtKind} {site : Nat} {sp : Schema.Span} {slots : List Nat}
  {code : Block} {R : Store → Prop}

theorem checked (selected : selection p slots = true)
    (inv : Inv slots.contains root p b (pos saved i x n spine) (active outer dst room input i s))
    (found : machine.fetch x = some (⟨k,site,sp⟩,y)) (tag : Machine.marked p k = true)
    (fresh : spent machine b (pos saved i x n spine) = false)
    (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ g a, Machine.check p (active outer dst room input i s) k = some (g,a) := by
  have progress := advance (f := root.fn) (closedCalls selected) inv fresh w rs
  cases pass : Machine.check p (active outer dst room input i s) k with
  | some pair => exact ⟨pair.1,pair.2,rfl⟩
  | none =>
    simp only [pos,effectAt,found] at progress
    simp [Machine.perform,Machine.engine,tag,pass,Checked,Static.Named] at progress

theorem branchAction {cond : Schema.Operand} {yes no : Block}
    (idx : p.fns[i]? = some f) (quiet : Goal.stays cond = true)
    (s : Store) (outer : List Calls.Act) (dst : Option Nat) (room : Nat) (input : Calls.Oracle)
    (w : Effects.World) (rs : Machine.Tape obs) :
    Machine.perform p ⟨active outer dst room input i s,w,rs⟩ (.If cond yes no) = .error .invalid ∨
      ∃ v : Bool, Full.readOperand s cond = some (Full.bit v,s) ∧
        Machine.perform p ⟨active outer dst room input i s,w,rs⟩ (.If cond yes no) =
          .ok {data := ⟨active outer dst room input i s,w,rs⟩,advice := {condition := v}} := by
  have noMoves : Calls.moved cond = [] := by cases cond <;> first | rfl | contradiction
  simp only [Machine.perform,Machine.marked,Bool.false_eq_true,ite_false,Calls.perform,
    active,idx,Calls.touched,noMoves,Calls.inside,Full.perform,Full.branch]
  cases read : Full.readOperand s cond with
  | none => exact .inl rfl
  | some pair =>
    obtain ⟨⟨k,children⟩,t⟩ := pair
    have same := @Goal.stayed (Goal.meaning p id) _ _ _ _ quiet read
    subst t
    cases k <;> try exact .inl rfl
    cases children <;> first | exact .inl rfl | exact .inr ⟨_,rfl,rfl⟩

private theorem ordinary (idx : p.fns[i]? = some f) (kind : localOp k = true)
    (s : Store) (outer : List Calls.Act) (dst : Option Nat) (room : Nat) (input : Calls.Oracle)
    (w : Effects.World) (rs : Machine.Tape obs) :
    Machine.perform p ⟨active outer dst room input i s,w,rs⟩ k =
      match Calls.inside f s k with
      | .error e => .error e
      | .ok d => .ok ⟨⟨active outer dst room input i d.data,w,rs⟩,d.advice,d.result⟩ := by
  have unmarked : Machine.marked p k = false := by
    cases k <;> first | rfl | contradiction
  have writable : ((Calls.touched k).all fun l => !([] : List Nat).contains l) = true := by simp
  simp only [Machine.perform,unmarked,Bool.false_eq_true,↓reduceIte,
    Calls.perform,active,idx,Full.must,Full.require,writable]
  cases k <;> try contradiction
  all_goals
    simp only [Bind.bind,Except.bind]
    generalize Calls.inside f s _ = z
    cases z <;> rfl

variable [Meaning]

theorem ordinaryStep (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (inv : Inv slots.contains root p b (pos saved i x n spine) (active outer dst room input i s))
    (rest : machine.rest x = ⟨k,site,sp⟩::code) (kind : localOp k = true)
    (left : Wrapper.Pending p f args (machine.rest x) s R)
    (fresh : spent machine b (pos saved i x n spine) = false) (rs : Machine.Tape obs)
    {Q : Machine.Goal Window} {I : Continue Window}
    (resume : ∀ y t, machine.rest y = code → Wrapper.Pending p f args code t R →
      I (pos saved i y (n+1) spine) (active outer dst room input i t) w) :
    localGoal p b Q I (pos saved i x n spine)
      (effectAt machine (Machine.engine obs) p entry ⟨active outer dst room input i s,w,rs⟩
        (pos saved i x n spine).live.stack) := by
  obtain ⟨y,found,after⟩ := unroll rest
  rw [rest] at left
  obtain ⟨_,_,_,_,_,_,_,step,first,model,_,tail⟩ := Wrapper.Pending.headStep left
  obtain ⟨safe,go⟩ := localFacts kind step first model
  have progress := advance (f := entry) (closedCalls selected) inv fresh w rs
  simp only [show (pos saved i x n spine).live.stack = .block x :: spine from rfl,
    effectAt,found,Machine.engine] at progress ⊢
  rw [ordinary idx kind s outer dst room input w rs] at progress ⊢
  cases actual : Calls.inside f s k with
  | error why => exact safe why actual
  | ok d =>
    rw [actual] at progress
    have shape : Calls.shape p (active outer dst room input i d.data) = true := progress.1
    have typed : Full.typed p f d.data = true := by
      simp only [Calls.shape,Calls.State.acts,active,List.all_cons,Bool.and_eq_true,idx] at shape
      exact shape.1
    obtain ⟨no,_,plan',τ,ρ',next,same,holds⟩ := go d actual typed
    have enough : ¬ n+1 > b.steps := by have := time found fresh; omega
    have quiet := Goal.calm p actual
    have ctrl : (Raw.step machine p b d.advice (pos saved i x n spine)).state =
        pos saved i y (n+1) spine := by
      simp [pos,Raw.step,Raw.dispatch,found,Raw.fetch,quiet.1,enough,plan',Raw.atom,
        quiet.2.1,Raw.act]
    simp only [localGoal,ctrl,no]
    exact resume y d.data after (tail τ next d.data ρ' same holds)

#print axioms ordinaryStep
#print axioms branchAction
#print axioms checked
end Makoto.S1.HostLive.StaticFlow.Sequence.Nested
