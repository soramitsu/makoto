import HostReaderStage

/-! Discharge every step along the credential path. The only variable
    length interval is the call into the size comparison. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Reader
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {g entry : Func} {c : Raw.Config Window}
  {m : Calls.State} {b : Raw.Budget} {H : Nat} {w : Effects.World}
  {I : Continue Window} {Q : Machine.Goal Window} {slots : List Nat}
  {root : Origin} {obs : Machine.Obs}

/-- Only the checked proof under the current interpretation is needed.
    The proof can come from the ordered questions of any program. -/
structure PairLeaf (p : Schema.Program) (f : Func) (code : Block)
    (rows : List Obligation) : Prop where
  fn : p.fns[5]? = some f
  decl : Calls.declared p f = true
  ordinary : f.intrinsic = none
  params : f.params = [⟨0,.Value⟩,⟨1,.Value⟩]
  finite : f.mayDiverge = false
  body : f.body = some code
  checked : Static.block p f code (Static.begin f) = some ⟨none,[]⟩
  generated : Goal.goals p f = some rows
  valid : Wrapper.AllGoals p rows
  tree : valueTree code = true
  cost : valueCost code ≤ 12

def Helper (p : Schema.Program) := ∃ f code rows, PairLeaf p f code rows

theorem step (selected : selection p slots = true) (idx : p.fns[6]? = some g)
    (params : g.params = [⟨0,.Ref⟩,⟨1,.RefMut⟩]) (helper : Helper p)
    (agree : HostQuestions.Fixed.Agrees p obs)
    (inv : Inv slots.contains root p b c m)
    (here : Open p g I H c m) (fresh : spent machine b c = false) (rs : Machine.Tape obs) :
    localGoal p b Q (live p g I H) c
      (effectAt machine (Machine.engine obs) p entry ⟨m,w,rs⟩ c.live.stack) := by
  obtain ⟨l,deadline,views,keys,caller,x,n,s,rfl,rfl,left,phase⟩ := here
  generalize rest : machine.rest x = code at phase
  cases phase with
  | start test enough prep =>
    unfold accepts at test
    split at test <;> try contradiction
    apply Nested.lentHost selected idx agree inv rest test (by simp [params]) prep left fresh rs
    intro y out u after model kept
    refine .inl (.inr ⟨l,deadline,views,keys,caller,y,n+1,out,rfl,rfl,?_,?_⟩)
    · rw [after]; exact model
    · rw [after]; exact .copied (by omega) kept
  | copied enough lengths =>
    apply Nested.lentStep (views := l.views) (back := l.back) (outer := l.up::l.outer)
      (dst := some l.dst) (room := l.space) (input := l.input) (s := s)
      selected idx inv rest rfl (by rw [views]; rfl) left fresh rs
    rintro y t after model ⟨d,actual,rfl⟩ _
    refine .inl (.inr ⟨l,deadline,views,keys,caller,y,n+1,d.data,rfl,rfl,?_,?_⟩)
    · rw [after]; exact model
    · rw [after]; exact .length (by omega) (Nested.keptCopy params lengths actual)
  | length enough lengths =>
    apply Nested.lentStep (views := l.views) (back := l.back) (outer := l.up::l.outer)
      (dst := some l.dst) (room := l.space) (input := l.input) (s := s)
      selected idx inv rest rfl (by rw [views]; rfl) left fresh rs
    rintro y t after model ⟨d,actual,rfl⟩ _
    refine .inl (.inr ⟨l,deadline,views,keys,caller,y,n+1,d.data,rfl,rfl,?_,?_⟩)
    · rw [after]; exact model
    · rw [after]; exact .pair (by omega) (Nested.keptLen params lengths actual)
  | pair enough lengths =>
    obtain ⟨f,body,rows,leaf⟩ := helper
    have cost := leaf.cost
    obtain ⟨y,found,after⟩ := unroll rest
    apply Nested.timedPairStep (views := l.views) (back := l.back) (outer := l.up::l.outer)
      (home := some l.dst) (depth := l.space) (input := l.input) (s := s)
      selected idx inv found leaf.fn leaf.decl leaf.ordinary leaf.params leaf.finite leaf.body
      leaf.checked leaf.generated leaf.valid (fun _ _ _ _ => treeBound p f _ leaf.tree)
      (by omega) fresh rs
    intro a t z u read₀ read₁
    rw [rest] at left
    obtain ⟨pre,delivered⟩ := Wrapper.valuePair left leaf.fn leaf.ordinary leaf.params read₀ read₁
    refine ⟨pre,?_⟩
    intro v r out has post sent typed k early
    refine .inr ⟨l,deadline,views,keys,caller,y,k,out,rfl,rfl,?_,?_⟩
    · rw [after]; exact delivered v r out has post sent typed
    · rw [after]
      exact .finish (by omega) (Nested.keptPair params lengths read₀ read₁ sent)
  | finish enough lengths =>
    apply Nested.lentReturn selected idx inv keys rest left lengths fresh rs
    intro v u has complete spans post sent shape
    exact .inl (.inl (caller v s u has complete spans post sent shape w (n+1) (by omega)))

#print axioms step
end Makoto.S1.HostLive.StaticFlow.Sequence.Reader
