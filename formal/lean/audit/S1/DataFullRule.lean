import DataFullDrive
import DataRelations

/-! Local invariants, arbitrary live cuts and exact failure positions for
    any primitive interpreter. A rule quantifies over symbolic states and
    never mentions a successful run. -/
namespace Makoto.S1.Raw.Full
open Schema
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

variable {C S V E : Type}

def Rule (cur : Cursor C) (m : Engine S V E) (p : Program) (f : Func) (b : Budget)
    (I : Config C → S → Prop) (Q : V → S → Prop) :=
  ∀ c s, I c s → ∃ d, effectAt cur m p f s c.live.stack = .ok d ∧ m.shape p f d.data = true ∧
    let e := step cur p b d.advice c
    (e.status = .running ∧ d.result = none ∧ I e.state d.data) ∨
    (e.status = .returned ∧ ∃ v, d.result = some v ∧ m.finish p f d.data v = true ∧ Q v d.data)

variable {cur : Cursor C} {m : Engine S V E} {p : Program} {f : Func} {b : Budget}
variable {I : Config C → S → Prop} {Q : V → S → Prop}
variable {c z : Config C} {s t : S} {n : Nat} {d : Reply S V} {why : E} {i ticks : Nat}

/-- A control step that continues or returns was within the budget. -/
theorem unspent {a : Advice} (go : (step cur p b a c).status = .running ∨
    (step cur p b a c).status = .returned) : spent cur b c = false := by
  unfold spent
  unfold step at go
  split <;> rename_i top <;> try rfl
  · rw [top] at go
    simp only [dispatch,fetch] at go
    split at go <;> rename_i found
    · simp [found]
    · split at go
      · simp at go
      · split at go <;> rename_i over
        · simp [stop] at go
        · simp only [found,Option.isSome_some,Bool.true_and,decide_eq_false_iff_not]
          simp only [gt_iff_lt] at over
          omega
  · rw [top] at go
    simp only [dispatch,phaseStep] at go
    split at go <;> rename_i over
    · simp [stop] at go
    · simp only [decide_eq_false_iff_not]
      simp only [gt_iff_lt] at over
      omega

theorem jumps {leave : Bool} {n : Nat} {k : Spine C} {why : Trap}
    (bad : unwind leave n k = .error why) : why ≠ .steps := by
  induction k generalizing n with
  | nil => rintro rfl; simp [unwind] at bad
  | cons x k ih =>
    cases x with
    | block => exact ih (by simpa [unwind] using bad)
    | loop l q first =>
      cases n with
      | succ n => exact ih (by simpa [unwind] using bad)
      | zero => rintro rfl; cases q <;> simp [unwind] at bad

theorem acts {op : Op} (free : op ≠ .fault .steps) : (act cur b c op).status ≠ .abort .steps := by
  cases op <;> simp only [act,moving,stop]
  case fault why => rintro h; cases h; exact free rfl
  case jump d leave =>
    split <;> rename_i found
    · simp
    · simpa using jumps found
  case call => split <;> simp
  case ret => split <;> (try split) <;> simp
  all_goals simp

theorem plans {a : Advice} {stmt : Stmt} : plan p a stmt ≠ .fault .steps := by
  unfold plan
  split <;> (try unfold atom) <;> (try unfold invoke) <;> (repeat' split) <;> simp

/-- The driver reports an exhausted budget exactly when the control machine
    would stop for lack of steps. -/
theorem exhausted {a : Advice} (alone : a.moreTasks = false) :
    spent cur b c = true ↔ (step cur p b a c).status = .abort .steps := by
  unfold spent step
  cases top : c.live.stack with
  | nil => simp [dispatch,stop]
  | cons x k =>
    cases x with
    | block x =>
      simp only [dispatch,fetch,alone,Bool.and_false,Bool.false_eq_true,if_false]
      cases found : cur.fetch x with
      | none => simp [moving]
      | some pair =>
        simp only [Option.isSome_some,Bool.true_and,decide_eq_true_eq]
        split <;> rename_i over <;> simp only [gt_iff_lt] at over
        · simp only [stop,iff_true]; omega
        · simp only [acts plans,iff_false]; omega
    | loop l q first =>
      cases q <;> simp only [dispatch,phaseStep]
      case top =>
        simp only [decide_eq_true_eq]
        split <;> rename_i over <;> simp only [gt_iff_lt] at over
        · simp only [stop,iff_true]; omega
        · simp only [moving,reduceCtorEq,iff_false]; omega
      case head => split <;> (try split) <;> simp [stop,moving]
      case body => simp [moving]

/-- The rank of the control state pays for bookkeeping and for charged loop
    iterations. Only local obligations remain. -/
theorem total (proof : Rule cur m p f b I Q) (start : I c s) (enough : rank b c < n) :
    ∃ out, drive cur m p f b n c s = .success out ∧ Q out.value out.memory := by
  induction n generalizing c s with
  | zero => omega
  | succ n ih =>
    obtain ⟨d,ok,typed,dispatch⟩ := proof c s start
    dsimp only at dispatch
    rw [drive]
    rcases dispatch with ⟨running,none,next⟩|⟨done,x,some,closed,post⟩
    · have smaller := decreases cur p b d.advice c (by rw [running]; rfl)
      obtain ⟨out,result,valid⟩ := ih next (by omega)
      simp only [unspent (.inl running),ok,typed,if_true,running,none,result,Outcome.before,
        Bool.false_eq_true,if_false]
      exact ⟨_,rfl,valid⟩
    · simp only [unspent (.inr done),ok,typed,if_true,done,some,closed,Bool.false_eq_true,if_false]
      exact ⟨_,rfl,post⟩

theorem contract (law : Lawful m) (proof : Rule cur m p f b I Q) (start : I c s)
    (distinct : (m.books s).Nodup) (enough : rank b c < n) :
    ∃ out, drive cur m p f b n c s = .success out ∧ Q out.value out.memory ∧
      Correct cur m p f b c s out := by
  obtain ⟨out,ok,post⟩ := total proof start enough
  exact ⟨out,ok,post,correct law distinct ok⟩

variable (cur m p f b)

def Go (c : Config C) (s : S) (d : Reply S V) : Prop :=
  effectAt cur m p f s c.live.stack = .ok d ∧ m.shape p f d.data = true ∧
  (step cur p b d.advice c).status = .running ∧ d.result = none

/-- Every store that a run can reach before it returns or stops. -/
inductive Live : Nat → Config C → S → Config C → S → Prop where
  | here (c : Config C) (s : S) : Live 0 c s c s
  | more {n : Nat} {c z : Config C} {s t : S} {d : Reply S V} (go : Go cur m p f b c s d)
      (later : Live n (step cur p b d.advice c).state d.data z t) : Live (n+1) c s z t

def Proposed (s : S) (d : Reply S V) : Prop :=
  (emitted m d.result ++ m.books d.data).Perm (m.books s) ∧
  (emitted m d.result ++ m.books d.data).Nodup ∧ m.gone s <:+ m.gone d.data

def Fails (c : Config C) (s : S) (why : E) : Prop :=
  if spent cur b c then why = m.limit else
  match effectAt cur m p f s c.live.stack with
  | .error e => why = e
  | .ok d =>
    if m.shape p f d.data then
      match (step cur p b d.advice c).status,d.result with
      | .running,none => False
      | .returned,some v => m.finish p f d.data v = false ∧ why = m.invalid
      | _,_ => why = m.stuck
    else why = m.invalid

def Stops (fuel : Nat) (c : Config C) (s : S) (why : E) (i ticks : Nat) : Prop :=
  i = place cur c.live.stack ∧
   ((fuel = 0 ∧ why = m.limit ∧ ticks = c.ticks) ∨
    (0 < fuel ∧ ticks = c.ticks + 1 ∧ Fails cur m p f b c s why))

variable {cur m p f b}

theorem tentative (law : Lawful m) (prior : valid m p f s t)
    (ok : effectAt cur m p f t z.live.stack = .ok d) : Proposed m s d := by
  have kept := keeps law ok
  have perm := balanced kept
  exact ⟨perm.trans prior.2.1,perm.symm.nodup prior.2.2.1,prior.2.2.2.trans kept.2⟩

/-- Every reached store conserves the initial identities. So does each
    proposed effect, whether or not the driver then commits it. -/
theorem preserved (law : Lawful m) (path : Live cur m p f b n c s z t)
    (shape : m.shape p f s = true) (distinct : (m.books s).Nodup) :
    valid m p f s t ∧ n + rank b z ≤ rank b c ∧
      (∀ d, effectAt cur m p f t z.live.stack = .ok d → Proposed m s d) := by
  suffices h : valid m p f s t ∧ n + rank b z ≤ rank b c from
    ⟨h.1,h.2,fun _ ok => tentative law h.1 ok⟩
  induction path with
  | here c s => exact ⟨⟨shape,List.Perm.refl _,distinct,List.suffix_refl _⟩,by simp⟩
  | @more n c z s t d go later ih =>
    have first := checkedStep (f := f) (p := p) (keeps law go.1) distinct go.2.1 go.2.2.2
    obtain ⟨rest,bound⟩ := ih first.1 first.2.2.1
    have smaller : rank b (step cur p b d.advice c).state < rank b c :=
      decreases cur p b d.advice c (by rw [go.2.2.1]; rfl)
    exact ⟨composed first rest,by omega⟩

theorem locateFailure (bad : drive cur m p f b n c s = .rejected why i ticks) :
    ∃ k z t, k ≤ n ∧ Live cur m p f b k c s z t ∧ Stops cur m p f b (n-k) z t why i ticks := by
  induction n generalizing c s why i ticks with
  | zero =>
    cases bad
    exact ⟨0,c,s,by omega,.here ..,rfl,.inl ⟨rfl,rfl,rfl⟩⟩
  | succ n ih =>
    have here : ∀ {x}, Fails cur m p f b c s x →
        ∃ k z t, k ≤ n+1 ∧ Live cur m p f b k c s z t ∧
          Stops cur m p f b (n+1-k) z t x (place cur c.live.stack) (c.ticks+1) :=
      fun h => ⟨0,c,s,by omega,.here ..,rfl,.inr ⟨by omega,rfl,h⟩⟩
    rw [drive] at bad
    dsimp only at bad
    split at bad
    · rename_i over
      cases bad
      exact here (by simp only [Fails,over,if_true])
    rename_i under
    split at bad
    · rename_i failure
      cases bad
      exact here (by simp only [Fails,under,failure,if_false,Bool.false_eq_true])
    rename_i d data
    split at bad
    · rename_i shaped
      split at bad
      · rename_i running none
        cases rest : drive cur m p f b n (step cur p b d.advice c).state d.data with
        | success q => rw [rest] at bad; contradiction
        | rejected e j k =>
          obtain ⟨k,z,t,bound,path,endAt⟩ := ih rest
          rw [rest] at bad
          cases bad
          refine ⟨k+1,z,t,by omega,.more ⟨data,shaped,running,none⟩ path,?_⟩
          simpa using endAt
      · rename_i v done value
        split at bad <;> try contradiction
        rename_i openAtReturn
        cases bad
        exact here (by simp [Fails,under,data,shaped,done,value,openAtReturn])
      · cases bad
        exact here (by simp only [Fails,under,data,shaped,if_true,if_false,Bool.false_eq_true])
    · rename_i mismatch
      cases bad
      exact here (by simp only [Fails,under,data,mismatch,if_false,Bool.false_eq_true])

theorem beforeFailure (law : Lawful m) (shape : m.shape p f s = true)
    (distinct : (m.books s).Nodup) (bad : drive cur m p f b n c s = .rejected why i ticks) :
    ∃ k z t, k ≤ n ∧ Live cur m p f b k c s z t ∧ Stops cur m p f b (n-k) z t why i ticks ∧
      valid m p f s t ∧ k + rank b z ≤ rank b c ∧
      (∀ d, effectAt cur m p f t z.live.stack = .ok d → Proposed m s d) := by
  obtain ⟨k,z,t,bound,path,stop⟩ := locateFailure bad
  exact ⟨k,z,t,bound,path,stop,preserved law path shape distinct⟩

theorem reaches (rule : Rule cur m p f b I Q) (start : I c s)
    (path : Live cur m p f b n c s z t) : I z t := by
  induction path with
  | here => exact start
  | @more n c z s t d go later ih =>
    obtain ⟨x,eval,_,dispatch⟩ := rule c s start
    rw [go.1] at eval
    cases eval
    dsimp only at dispatch
    rcases dispatch with ⟨_,_,next⟩|⟨endAt,_⟩
    · exact ih next
    · rw [go.2.2.1] at endAt
      contradiction

theorem noFault (rule : Rule cur m p f b I Q) (start : I c s) : ¬ Fails cur m p f b c s why := by
  obtain ⟨d,eval,shape,dispatch⟩ := rule c s start
  dsimp only at dispatch
  rcases dispatch with ⟨active,none,_⟩|⟨done,v,some,closed,_⟩
  · simp [Fails,unspent (.inl active),eval,shape,active,none]
  · simp [Fails,unspent (.inr done),eval,shape,done,some,closed]

theorem resume (law : Lawful m) (rule : Rule cur m p f b I Q) (start : I c s)
    (shape : m.shape p f s = true) (distinct : (m.books s).Nodup)
    (path : Live cur m p f b n c s z t) :
    I z t ∧ valid m p f s t ∧ ∃ out,
      drive cur m p f b (rank b z + 1) z t = .success out ∧ Q out.value out.memory ∧
      Correct cur m p f b z t out ∧ final m p f s out.memory out.value := by
  have inside := reaches rule start path
  have prior := (preserved law path shape distinct).1
  obtain ⟨out,ok,post,all⟩ := contract law rule inside prior.2.2.1 (Nat.lt_succ_self _)
  exact ⟨inside,prior,out,ok,post,all,ended prior all.2.2.2.1⟩

/-- Under a rule the only possible failure is too little evaluation fuel. -/
theorem onlyExhausted (rule : Rule cur m p f b I Q) (start : I c s)
    (bad : drive cur m p f b n c s = .rejected why i ticks) :
    why = m.limit ∧ ∃ z t, Live cur m p f b n c s z t ∧ I z t ∧
      i = place cur z.live.stack ∧ ticks = z.ticks := by
  obtain ⟨k,z,t,bound,path,pos,stop⟩ := locateFailure bad
  have inside := reaches rule start path
  rcases stop with ⟨empty,limit,count⟩|⟨_,_,fault⟩
  · have eq : n = k := by omega
    subst k
    exact ⟨limit,z,t,path,inside,pos,count⟩
  · exact False.elim (noFault rule inside fault)

/-- The interpreter as an instance of the relational obligations. No choice
    is left to a nondeterministic control policy. -/
def answers (m : Engine S V E) (p : Program) (f : Func) : Relational.Replies (S × Option V) :=
  fun pc s x => x = match effectAt machine m p f s.1 pc.live.stack with
    | .error _ => none
    | .ok d => if m.shape p f d.data then some (d.advice,d.data,d.result) else none

theorem relational {I : Config Window → S → Prop} (rule : Rule machine m p f b I Q) :
    Relational.Rule p b (answers m p f) (fun pc st => st.2 = none ∧ I pc st.1)
      (fun _ st => ∃ v, st.2 = some v ∧ m.finish p f st.1 v = true ∧ Q v st.1) := by
  intro pc s h
  obtain ⟨d,effect,types,dispatch⟩ := rule _ _ h.2
  have eq : ∀ x, answers m p f pc s x ↔ x = some (d.advice,d.data,d.result) := by
    intro x
    simp only [answers,effect,types,if_true]
  refine ⟨⟨_,(eq _).mpr rfl⟩,?_⟩
  intro x hit
  rw [(eq x).mp hit]
  dsimp only at dispatch
  rcases dispatch with ⟨go,empty,next⟩ | ⟨done,v,value,endAt,post⟩
  · simp only [Relational.valid,go,continuing,if_true,empty,next,and_self]
  · simp only [Relational.valid,done,continuing,Bool.false_eq_true,if_false]
    exact ⟨True.intro,v,value,endAt,post⟩

#print axioms unspent
#print axioms exhausted
#print axioms total
#print axioms contract
#print axioms preserved
#print axioms beforeFailure
#print axioms noFault
#print axioms resume
#print axioms onlyExhausted
#print axioms relational
end Makoto.S1.Raw.Full
