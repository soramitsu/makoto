import HostNestedControl

/-! A nested activation can either return, continue in the same
    function, or take an ordinary edge. The edge handler receives
    the exact program position, post-call deadline and pending rows. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Nested
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {f g entry : Func} {x : Window}
  {i h n H N site : Nat} {allow : Policy} {J : Continue Window} {b : Raw.Budget} {Q : Machine.Goal Window}
  {slots : List Nat} {root : Origin} {obs : Machine.Obs} {sp : Schema.Span}
  {w : Effects.World} {t : Suspended} {I : Continue Window}
  {s : Store} {spine : Raw.Spine Window} {code : Block}

omit [Meaning] in
theorem widen {c : Raw.Config Window} {action : X (Machine.Change obs)}
    (lift : ∀ c m w, I c m w → J c m w)
    (step : localGoal p b Q I c action) : localGoal p b Q J c action := by
  cases action with
  | error => exact step
  | ok d =>
    simp only [localGoal] at step ⊢
    cases eq : d.result <;> rw [eq] at step
    · exact lift _ _ _ step
    · exact step

def Edge (p : Schema.Program) (b : Raw.Budget) (f entry : Func) (i : Nat) (allow : Policy)
    (slots : List Nat) (root : Origin) (obs : Machine.Obs)
    (N H : Nat) (I J : Continue Window) (Q : Machine.Goal Window) :=
  ∀ t : Suspended, ∀ x n spine s h dst k xs site span code w,
    Inv slots.contains root p b (t.atPC i x n spine) (t.data i s) →
    machine.rest x = ⟨.Call (some dst) (.Fn k) xs [],site,span⟩::code →
    allow k xs = true → t.deadline ≤ H → Returns p f t I →
    room N t.deadline n h → Timing 0 h n (machine.rest x) spine →
    plan p allow code = true → stack p allow spine →
    Wrapper.Pending p f [] (machine.rest x) s (Resumes p f [] spine) →
    spent machine b (t.atPC i x n spine) = false → ∀ rs : Machine.Tape obs,
    localGoal p b Q J (t.atPC i x n spine)
      (effectAt machine (Machine.engine obs) p entry ⟨t.data i s,w,rs⟩
        (t.atPC i x n spine).live.stack)

theorem dispatch {c : Raw.Config Window} {m : Calls.State}
    (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (params : f.params = []) (agree : HostQuestions.Fixed.Agrees p obs)
    (inv : Inv slots.contains root p b c m)
    (here : Running p f i allow N H I c m w)
    (fresh : spent machine b c = false) (rs : Machine.Tape obs)
    (lift : ∀ c m w, inside p f i allow N H I c m w → J c m w)
    (call : Edge p b f entry i allow slots root obs N H I J Q) :
    localGoal p b Q J c
      (effectAt machine (Machine.engine obs) p entry ⟨m,w,rs⟩ c.live.stack) := by
  obtain ⟨t,deadline,returnTo,x,n,spine,s,h,rfl,rfl,allowed,length,test,stacked,left⟩ := here
  generalize rest : machine.rest x = pending at test
  unfold plan at test
  split at test
  · rw [rest] at left
    exact widen lift (pop rest stacked deadline returnTo allowed length left.leave rs)
  · exact widen lift (deliver selected idx params inv rest returnTo allowed length left fresh rs)
  · simp only [Bool.and_eq_true] at test
    exact widen lift (branch idx rest test.1.1.1 test.1.1.2 test.1.2 test.2 stacked deadline returnTo
      allowed length left fresh rs)
  · obtain ⟨tag,tail⟩ := Bool.and_eq_true_iff.mp test
    rcases Bool.or_eq_true_iff.mp tag with yes | extra
    · exact widen lift (host selected idx agree inv rest yes deadline returnTo allowed length tail
        stacked left fresh rs)
    · exact call t x n spine s h _ _ _ _ _ _ w inv rest extra deadline returnTo allowed length
        tail stacked left fresh rs
  · obtain ⟨kind,tail⟩ := Bool.and_eq_true_iff.mp test
    apply consoleStep idx rest kind left fresh rs
    intro y u after next
    apply lift
    apply resume (x := y) (s := u) deadline returnTo (remains allowed (Nat.le_succ _)) _ _ stacked
    · rw [after]; exact next
    · rw [after]; rw [rest] at length; simp only [Timing,paths] at length ⊢; omega
    · rw [after]; exact tail
  · obtain ⟨kind,tail⟩ := Bool.and_eq_true_iff.mp test
    apply ordinaryStep selected idx inv rest kind left fresh rs
    intro y u after next
    apply lift
    apply resume (x := y) (s := u) deadline returnTo (remains allowed (Nat.le_succ _)) _ _ stacked
    · rw [after]; exact next
    · rw [after]; rw [rest] at length; exact ordinaryTime kind length
    · rw [after]; exact tail

#print axioms dispatch
end Makoto.S1.HostLive.StaticFlow.Sequence.Nested
