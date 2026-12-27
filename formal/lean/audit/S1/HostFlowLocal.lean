import HostFlowOrdinary

/-! Apply the data semantics to local, nonbranching instructions inside
    a host body. Flow progress supplies the typed store. Symbolic claims
    exclude named faults and justify the remaining generated obligations. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {f : Func} {args : List Full.Value} {spine : Raw.Spine Window}
  {i n : Nat} {x : Window} {s : Store} {b : Raw.Budget}
  {w : Effects.World} {obs : Machine.Obs} {input : Calls.Oracle}
  {k : StmtKind} {site : Nat} {sp : Schema.Span} {slots : List Nat}
  {code : Block}

theorem ordinaryStep (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (inv : Inv slots.contains ⟨f,args⟩ p b (pos i x n spine) (Calls.boot f i s b input))
    (rest : machine.rest x = ⟨k,site,sp⟩::code) (kind : localOp k = true)
    (left : Wrapper.Suffix p f args (machine.rest x) s)
    (fresh : spent machine b (pos i x n spine) = false) (rs : Machine.Tape obs)
    {Q : Machine.Goal Window} {I : Continue Window}
    (resume : ∀ y t, machine.rest y = code → Wrapper.Suffix p f args code t →
      I (pos i y (n+1) spine) (Calls.boot f i t b input) w) :
    localGoal p b Q I (pos i x n spine)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (pos i x n spine).live.stack) := by
  obtain ⟨y,found,after⟩ := unroll rest
  rw [rest] at left
  obtain ⟨entry,m,vers,σ,o,ρ,ℓ,gen,sound,model,base⟩ := left
  rw [HostQuestions.block] at gen
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at gen
  obtain ⟨a,step,tail⟩ := gen
  have first : Sound p true a.goals := by
    cases next : a.next with
    | none =>
      rw [next] at tail
      simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at tail
      obtain ⟨_,_,rfl⟩ := tail
      exact sound
    | some τ =>
      rw [next] at tail
      simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at tail
      obtain ⟨_,_,rfl⟩ := tail
      exact sound.left
  obtain ⟨safe,go⟩ := localFacts kind step first model
  have progress := advance (f := f) (closedCalls selected) inv fresh w rs
  simp only [show (pos i x n spine).live.stack = .block x :: spine from rfl,effectAt,found,
    Machine.engine] at progress ⊢
  rcases ordinary idx kind s b input w rs with bad | run
  · rw [bad]
    exact fun named => named.1 rfl
  rw [run] at progress ⊢
  cases actual : Calls.inside f s k with
  | error why =>
    exact safe why actual
  | ok d =>
    rw [actual] at progress
    have shape : Calls.shape p (Calls.boot f i d.data b input) = true := progress.1
    have typed : Full.typed p f d.data = true := by
      simpa [Calls.shape,Calls.State.acts,Calls.boot,idx] using shape
    obtain ⟨no,_,plan',τ,ρ',next,same,holds⟩ := go d actual typed
    rw [next] at tail
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at tail
    obtain ⟨last,generated,rfl⟩ := tail
    have enough : ¬ n+1 > b.steps := by have := time found fresh; omega
    have quiet := Goal.calm p actual
    have ctrl : (Raw.step machine p b d.advice (pos i x n spine)).state = pos i y (n+1) spine := by
      simp [pos,Raw.step,Raw.dispatch,found,Raw.fetch,quiet.1,enough,plan',Raw.atom,
        quiet.2.1,Raw.act]
    simp only [localGoal,ctrl,no]
    refine resume y d.data after ⟨entry,_,_,_,_,_,_,generated,sound.right,holds,
      Nat.le_refl _,?_⟩
    exact fun _ agree => base.past _ (same.trans (agree.less (Nat.le_add_right _ _)))

#print axioms ordinaryStep
end Makoto.S1.HostLive.StaticFlow.Sequence
