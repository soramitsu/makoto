import HostFlowOrdinary
import HostPendingHead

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
  {code : Block} {R : Store → Prop}

theorem ordinaryStep (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (inv : Inv slots.contains ⟨f,args⟩ p b (pos i x n spine) (Calls.boot f i s b input))
    (rest : machine.rest x = ⟨k,site,sp⟩::code) (kind : localOp k = true)
    (left : Wrapper.Pending p f args (machine.rest x) s R)
    (fresh : spent machine b (pos i x n spine) = false) (rs : Machine.Tape obs)
    {Q : Machine.Goal Window} {I : Continue Window}
    (resume : ∀ y t, machine.rest y = code → Wrapper.Pending p f args code t R →
      I (pos i y (n+1) spine) (Calls.boot f i t b input) w) :
    localGoal p b Q I (pos i x n spine)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (pos i x n spine).live.stack) := by
  obtain ⟨y,found,after⟩ := unroll rest
  rw [rest] at left
  obtain ⟨_,_,_,_,_,_,_,step,first,model,_,tail⟩ := Wrapper.Pending.headStep left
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
    have enough : ¬ n+1 > b.steps := by have := time found fresh; omega
    have quiet := Goal.calm p actual
    have ctrl : (Raw.step machine p b d.advice (pos i x n spine)).state = pos i y (n+1) spine := by
      simp [pos,Raw.step,Raw.dispatch,found,Raw.fetch,quiet.1,enough,plan',Raw.atom,
        quiet.2.1,Raw.act]
    simp only [localGoal,ctrl,no]
    exact resume y d.data after (tail τ next d.data ρ' same holds)

#print axioms ordinaryStep
end Makoto.S1.HostLive.StaticFlow.Sequence
