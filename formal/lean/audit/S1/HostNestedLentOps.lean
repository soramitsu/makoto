import HostNestedLent
import HostFlowResume

/-! A nested function can use local operations while holding an exclusive
    loan. Shared views must remain untouched. Expose the actual store
    change to the continuation so it can track borrowed lengths. -/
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

variable {views : List Nat} {back : Calls.Targets}

private theorem lentAction (idx : p.fns[i]? = some f) (kind : localOp k = true)
    (writable : ((Calls.touched k).all fun l => !views.contains l) = true)
    (s : Store) (outer : List Calls.Act) (dst : Option Nat) (room : Nat) (input : Calls.Oracle)
    (w : Effects.World) (rs : Machine.Tape obs) :
    Machine.perform p ⟨lent outer dst room input i s views back,w,rs⟩ k =
      match Calls.inside f s k with
      | .error e => .error e
      | .ok d => .ok ⟨⟨lent outer dst room input i d.data views back,w,rs⟩,d.advice,d.result⟩ := by
  have unmarked : Machine.marked p k = false := by
    cases k <;> first | rfl | contradiction
  simp only [Machine.perform,unmarked,Bool.false_eq_true,↓reduceIte,
    Calls.perform,lent,idx,Full.must,Full.require,writable]
  cases k <;> try contradiction
  all_goals
    simp only [Bind.bind,Except.bind]
    generalize Calls.inside f s _ = z
    cases z <;> rfl

variable [Meaning]

theorem lentStep (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (inv : Inv slots.contains root p b (pos saved i x n spine) (lent outer dst room input i s views back))
    (rest : machine.rest x = ⟨k,site,sp⟩::code) (kind : localOp k = true)
    (writable : ((Calls.touched k).all fun l => !views.contains l) = true)
    (left : Wrapper.Pending p f args (machine.rest x) s R)
    (fresh : spent machine b (pos saved i x n spine) = false) (rs : Machine.Tape obs)
    {Q : Machine.Goal Window} {I : Continue Window}
    (resume : ∀ y t, machine.rest y = code → Wrapper.Pending p f args code t R →
      (∃ d, Calls.inside f s k = .ok d ∧ d.data = t) → Full.typed p f t = true →
      I (pos saved i y (n+1) spine) (lent outer dst room input i t views back) w) :
    localGoal p b Q I (pos saved i x n spine)
      (effectAt machine (Machine.engine obs) p entry ⟨lent outer dst room input i s views back,w,rs⟩
        (pos saved i x n spine).live.stack) := by
  obtain ⟨y,found,after⟩ := unroll rest
  rw [rest] at left
  obtain ⟨_,_,_,_,_,_,_,step,first,model,_,tail⟩ := Wrapper.Pending.headStep left
  obtain ⟨safe,go⟩ := localFacts kind step first model
  have progress := advance (f := entry) (closedCalls selected) inv fresh w rs
  simp only [show (pos saved i x n spine).live.stack = .block x :: spine from rfl,
    effectAt,found,Machine.engine] at progress ⊢
  rw [lentAction idx kind writable s outer dst room input w rs] at progress ⊢
  cases actual : Calls.inside f s k with
  | error why => exact safe why actual
  | ok d =>
    rw [actual] at progress
    have shape : Calls.shape p (lent outer dst room input i d.data views back) = true := progress.1
    have typed : Full.typed p f d.data = true := by
      simp only [Calls.shape,Calls.State.acts,lent,List.all_cons,Bool.and_eq_true,idx] at shape
      exact shape.1
    obtain ⟨no,_,plan',τ,ρ',next,same,holds⟩ := go d actual typed
    have enough : ¬ n+1 > b.steps := by have := time found fresh; omega
    have quiet := Goal.calm p actual
    have ctrl : (Raw.step machine p b d.advice (pos saved i x n spine)).state =
        pos saved i y (n+1) spine := by
      simp [pos,Raw.step,Raw.dispatch,found,Raw.fetch,quiet.1,enough,plan',Raw.atom,
        quiet.2.1,Raw.act]
    simp only [localGoal,ctrl,no]
    exact resume y d.data after (tail τ next d.data ρ' same holds) ⟨d,actual,rfl⟩ typed

#print axioms lentStep
end Makoto.S1.HostLive.StaticFlow.Sequence.Nested
