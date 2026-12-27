import HostNestedControl

/-! Spend the reserved time at a value call and restart with the actual
    destination store. Returns, host actions and local instructions all
    discharge the same one-step obligation. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Nested
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {f g entry : Func} {x : Window}
  {i j h n H N site : Nat} {b : Raw.Budget} {Q : Machine.Goal Window}
  {slots : List Nat} {root : Origin} {obs : Machine.Obs} {sp : Schema.Span}
  {w : Effects.World} {t : Suspended} {I : Continue Window}
  {s : Store} {spine : Raw.Spine Window} {code : Block}

structure Helper (p : Schema.Program) (j N : Nat) : Prop where
  certified : ∃ g code rows, p.fns[j]? = some g ∧ Calls.declared p g = true ∧
    g.intrinsic = none ∧ g.params = [⟨0,.Value⟩] ∧ g.mayDiverge = false ∧
    g.body = some code ∧ Static.block p g code (Static.begin g) = some ⟨none,[]⟩ ∧
    Goal.goals p g = some rows ∧ (∀ o ∈ rows, o.Valid p) ∧
    ∀ v, Goal.Suits p g [v] → Goal.Requires p g [v] →
      Bound p g [.block (machine.start code)] (Goal.loaded g [v]) N

theorem value (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (helper : Helper p j N)
    (inv : Inv slots.contains root p b (t.atPC i x n spine) (t.data i s))
    {dst k : Nat} {xs : List Arg}
    (rest : machine.rest x = ⟨.Call (some dst) (.Fn k) xs [],site,sp⟩::code)
    (kind : byValue j k xs = true)
    (deadline : t.deadline ≤ H) (returnTo : Returns p f t I)
    (allowed : room N t.deadline n h) (length : Timing 0 h n (machine.rest x) spine)
    (tail : plan p j code = true) (stacked : stack p j spine)
    (left : Wrapper.Pending p f [] (machine.rest x) s (Resumes p f [] spine))
    (fresh : spent machine b (t.atPC i x n spine) = false) (rs : Machine.Tape obs) :
    localGoal p b Q (layers p f i j N H I) (t.atPC i x n spine)
      (effectAt machine (Machine.engine obs) p entry ⟨t.data i s,w,rs⟩
        (t.atPC i x n spine).live.stack) := by
  obtain ⟨g,body,rows,fn,decl,ordinary,params,finite,block,checked,generated,valid,bound⟩ :=
    helper.certified
  obtain ⟨same,op,rfl⟩ := valued kind
  subst k
  obtain ⟨next,found,after⟩ := unroll rest
  rw [rest] at length left
  have before : n + (paths max code (pendingTicks max spine) + 1) ≤ h := by
    simpa only [paths] using length.2
  obtain ⟨enough,restart⟩ := reserve allowed before
  apply timedValueStep selected idx inv found fn decl ordinary params finite block checked
    generated valid bound (Nat.le_trans enough deadline) fresh rs
  intro data u read
  obtain ⟨pre,delivered⟩ := Wrapper.valueCall left fn ordinary params read
  refine ⟨pre,?_⟩
  intro v store r live post sent typed a time
  refine .inr ⟨t,deadline,returnTo,next,a,spine,r,_,rfl,rfl,restart a time,?_⟩
  rw [after]
  exact ⟨⟨Nat.zero_le _,Nat.le_refl _⟩,tail,stacked,delivered v store r live post sent typed⟩

theorem work {c : Raw.Config Window} {m : Calls.State}
    (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (params : f.params = []) (agree : HostQuestions.Fixed.Agrees p obs)
    (helper : Helper p j N)
    (inv : Inv slots.contains root p b c m)
    (here : Running p f i j N H I c m w)
    (fresh : spent machine b c = false) (rs : Machine.Tape obs) :
    localGoal p b Q (layers p f i j N H I) c
      (effectAt machine (Machine.engine obs) p entry ⟨m,w,rs⟩ c.live.stack) := by
  obtain ⟨t,deadline,returnTo,x,n,spine,s,h,rfl,rfl,allowed,length,test,stacked,left⟩ := here
  generalize rest : machine.rest x = pending at test
  unfold plan at test
  split at test
  · rw [rest] at left
    exact pop rest stacked deadline returnTo allowed length left.leave rs
  · exact deliver selected idx params inv rest returnTo allowed length left fresh rs
  · simp only [Bool.and_eq_true] at test
    exact branch idx rest test.1.1.1 test.1.1.2 test.1.2 test.2 stacked deadline returnTo
      allowed length left fresh rs
  · obtain ⟨tag,tail⟩ := Bool.and_eq_true_iff.mp test
    rcases Bool.or_eq_true_iff.mp tag with yes | extra
    · exact host selected idx agree inv rest yes deadline returnTo allowed length tail stacked left fresh rs
    · exact value selected idx helper inv rest extra deadline returnTo allowed length tail stacked left fresh rs
  · obtain ⟨kind,tail⟩ := Bool.and_eq_true_iff.mp test
    apply ordinaryStep selected idx inv rest kind left fresh rs
    intro y u after next
    apply resume (x := y) (s := u) deadline returnTo (remains allowed (Nat.le_succ _)) _ _ stacked
    · rw [after]; exact next
    · rw [after]; rw [rest] at length; exact ordinaryTime kind length
    · rw [after]; exact tail

#print axioms value
#print axioms work
end Makoto.S1.HostLive.StaticFlow.Sequence.Nested
