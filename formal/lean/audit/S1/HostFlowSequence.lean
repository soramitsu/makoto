import HostSwitchAction
import HostSwitchJoin
import HostCaseTiming
import HostFlowKept
import HostFlowResume
import HostLocalRules
import HostArmSuffix
import HostArmAction

/-! Host operations interleaved with local statements. Each arm continues
    in its saved parent block unless it returns. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def source [Meaning] (args : List Full.Value) (low high : Nat) : Contract :=
  fun p f c m _ v => low ≤ c.ticks ∧ c.ticks ≤ high ∧ Goal.Promises p f args m.live.store v

variable {allow : Policy} {p : Schema.Program} {f : Func} {args : List Full.Value} {spine : Raw.Spine Window}
  {i n low high : Nat} {x : Window} {s : Store} {b : Raw.Budget}
  {w : Effects.World} {obs : Machine.Obs} {input : Calls.Oracle}
  {k : StmtKind} {site : Nat} {sp : Schema.Span} {slots : List Nat}
  {code : Block}

def phase [Meaning] (p : Schema.Program) (allow : Policy) (f : Func) (i : Nat) (args : List Full.Value)
    (b : Raw.Budget) (input : Calls.Oracle) (low high : Nat) : Continue Window :=
  fun c m _ => ∃ x n s spine, c = pos i x n spine ∧ m = Calls.boot f i s b input ∧
    Timing low high n (machine.rest x) spine ∧ chain p allow (machine.rest x) = true ∧
    checkedStack p allow spine ∧ Wrapper.Pending p f args (machine.rest x) s (Resumes p f args spine)

variable [Meaning]

private theorem call (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs)
    (inv : Inv slots.contains ⟨f,args⟩ p b (pos i x n spine) (Calls.boot f i s b input))
    {d j : Nat} {xs : List Arg}
    (rest : machine.rest x = ⟨.Call (some d) (.Fn j) xs [],site,sp⟩::code)
    (tag : Machine.marked p (.Call (some d) (.Fn j) xs []) = true)
    (length : Timing low high n (machine.rest x) spine) (tail : chain p allow code = true)
    (stack : checkedStack p allow spine)
    (left : Wrapper.Pending p f args (machine.rest x) s (Resumes p f args spine))
    (fresh : spent machine b (pos i x n spine) = false) (rs : Machine.Tape obs) :
    localGoal p b (source args low high p f) (phase p allow f i args b input low high) (pos i x n spine)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (pos i x n spine).live.stack) := by
  obtain ⟨next,found,after⟩ := unroll rest
  obtain ⟨g,a,pass⟩ := checked selected inv found tag fresh w rs
  obtain ⟨slot,prepared,_⟩ := Machine.checked pass
  change p.fns[i]? = some g at slot
  rw [idx] at slot
  cases slot
  obtain ⟨out,u,done⟩ := Machine.admitted pass rs w
  have complete := (exactStep prepared).mp ⟨_,done⟩
  rw [rest] at length left
  have model := hostTail left prepared (fun _ => agree) complete
  have ctrl : Raw.step machine p b {} (pos i x n spine) =
      ⟨.next,.running,pos i next (n+1) spine⟩ :=
    Machine.hostControl (stack := spine) rfl found pass (time found fresh)
  simp only [show (pos i x n spine).live.stack = .block x :: spine from rfl,effectAt,found]
  change localGoal _ _ _ _ _ (Machine.perform p ⟨Calls.boot f i s b input,w,rs⟩ (.Call (some d) (.Fn j) xs []))
  rw [Machine.host pass done]
  simp only [localGoal,ctrl]
  refine ⟨next,n+1,out,spine,rfl,rfl,?_,by rw [after]; exact tail,stack,by rw [after]; exact model⟩
  rw [after]
  simp only [Timing,paths] at length ⊢
  omega

private theorem ret (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (inv : Inv slots.contains ⟨f,args⟩ p b (pos i x n spine) (Calls.boot f i s b input))
    {arg : Option Schema.Operand} (rest : machine.rest x = [⟨.Return arg,site,sp⟩])
    (length : Timing low high n (machine.rest x) spine)
    (left : Wrapper.Pending p f args (machine.rest x) s (Resumes p f args spine))
    (fresh : spent machine b (pos i x n spine) = false) (rs : Machine.Tape obs) :
    localGoal p b (source args low high p f) (phase p allow f i args b input low high) (pos i x n spine)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (pos i x n spine).live.stack) := by
  obtain ⟨next,found,_⟩ := unroll rest
  rw [rest] at length left
  simp only [show (pos i x n spine).live.stack = .block x :: spine from rfl,effectAt,found]
  change localGoal _ _ _ _ _ (Machine.ordinary _ (Calls.perform _ _ _))
  rcases returnAction (s := s) (b := b) (input := input) (o := arg) idx with bad | ⟨v,t,read,run⟩
  · rw [bad]
    exact fun named => named.1 rfl
  have valid := Wrapper.finishAny left.suffix (keptOnReturn selected idx inv found run fresh) read
  rw [run]
  have enough : ¬ n+1 > b.steps := by have := time found fresh; omega
  refine ⟨?_,?_,valid⟩
  all_goals
    simp only [Timing,paths] at length
    simp [pos,Raw.step,Raw.dispatch,found,Raw.fetch,Raw.locking,enough,Raw.plan,Raw.act]
    omega

private theorem casesStep (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (inv : Inv slots.contains ⟨f,args⟩ p b (pos i x n spine) (Calls.boot f i s b input))
    {o : Schema.Operand} {as : List SwitchArm}
    (rest : machine.rest x = ⟨.Switch o as,site,sp⟩::code)
    (test : chainCases p allow as = true)
    (tail : chain p allow code = true) (stack : checkedStack p allow spine)
    (length : Timing low high n (machine.rest x) spine)
    (left : Wrapper.Pending p f args (machine.rest x) s (Resumes p f args spine))
    (fresh : spent machine b (pos i x n spine) = false) (rs : Machine.Tape obs) :
    localGoal p b (source args low high p f) (phase p allow f i args b input low high) (pos i x n spine)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (pos i x n spine).live.stack) := by
  obtain ⟨next,found,after⟩ := unroll rest
  rw [rest] at length left
  have progress := advance (f := f) (closedCalls selected) inv fresh w rs
  simp only [show (pos i x n spine).live.stack = .block x :: spine from rfl,effectAt,found,
    Machine.engine] at progress ⊢
  rcases switchAction (o := o) (as := as) idx s b input w rs with bad | ⟨d,ran,advice,_,run⟩
  · rw [bad]
    exact fun named => named.1 rfl
  rw [run] at progress ⊢
  have shape : Calls.shape p (Calls.boot f i d.data b input) = true := progress.1
  have typed : Full.typed p f d.data = true := by
    simpa [Calls.shape,Calls.State.acts,Calls.boot,idx] using shape
  obtain ⟨j,a,chosen,here,resumed⟩ := Wrapper.switchJoin left ran typed
  have mem := List.mem_of_getElem? here
  have ctrl := switchDispatch (p := p) found fresh here
  rw [advice,chosen]
  simp only [localGoal,ctrl]
  refine ⟨machine.start a.body,n+1,d.data,.block next :: spine,rfl,rfl,?_⟩
  rw [machine.init]
  refine ⟨caseTime after mem length,checkedCase mem test,?_,?_⟩
  · rw [checkedStack,after]
    exact ⟨tail,stack⟩
  · have resume : Resumes p f args (.block next :: spine) =
        fun t => Wrapper.Pending p f args code t (Resumes p f args spine) := by
      funext t
      rw [Resumes,after]
    rw [resume]
    exact resumed

private theorem arm (idx : p.fns[i]? = some f)
    {cond : Schema.Operand} {yes no : Block}
    (rest : machine.rest x = ⟨.If cond yes no,site,sp⟩::code) (quiet : Goal.stays cond = true)
    (one : chain p allow yes = true) (two : chain p allow no = true)
    (tail : chain p allow code = true) (stack : checkedStack p allow spine)
    (length : Timing low high n (machine.rest x) spine)
    (left : Wrapper.Pending p f args (machine.rest x) s (Resumes p f args spine))
    (fresh : spent machine b (pos i x n spine) = false) (rs : Machine.Tape obs) :
    localGoal p b (source args low high p f) (phase p allow f i args b input low high) (pos i x n spine)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (pos i x n spine).live.stack) := by
  obtain ⟨next,found,after⟩ := unroll rest
  rw [rest] at length left
  simp only [show (pos i x n spine).live.stack = .block x :: spine from rfl,effectAt,found,
    Machine.engine]
  rcases branchAction (yes := yes) (no := no) idx quiet s b input w rs with bad | ⟨v,read,run⟩
  · rw [bad]
    exact fun named => named.1 rfl
  rw [run]
  let taken := if v then yes else no
  have enough : ¬ n+1 > b.steps := by have := time found fresh; omega
  have ctrl : (Raw.step machine p b {condition := v} (pos i x n spine)).state =
      pos i (machine.start taken) (n+1) (.block next :: spine) := by
    simp [pos,Raw.step,Raw.dispatch,found,Raw.fetch,Raw.locking,enough,Raw.plan,
      Raw.act,Raw.moving,Raw.Config.set,taken]
  simp only [localGoal,ctrl]
  refine ⟨machine.start taken,n+1,s,.block next :: spine,rfl,rfl,?_⟩
  rw [machine.init]
  refine ⟨choose v after length,?_,?_,?_⟩
  · unfold taken
    split <;> assumption
  · rw [checkedStack,after]
    exact ⟨tail,stack⟩
  · have resume : Resumes p f args (.block next :: spine) =
        fun t => Wrapper.Pending p f args code t (Resumes p f args spine) := by
      funext t
      rw [Resumes,after]
    rw [resume]
    exact Wrapper.armJoin left read

/-- A direct call transfers control to an additional body. Keep the exact
    return site, caller and continuation obligations for that body. -/
def Transfer (p : Schema.Program) (allow : Policy) (f : Func) (i : Nat)
    (args : List Full.Value) (b : Raw.Budget) (input : Calls.Oracle)
    (c : Raw.Config Window) (m : Calls.State) :=
  ∃ x n s spine dst j xs site sp code, c = pos i x n spine ∧ m = Calls.boot f i s b input ∧
    machine.rest x = ⟨.Call (some dst) (.Fn j) xs [],site,sp⟩::code ∧
    allow j xs = true ∧ chain p allow code = true ∧ checkedStack p allow spine ∧
    Wrapper.Pending p f args (machine.rest x) s (Resumes p f args spine)

theorem single {c : Raw.Config Window} {m : Calls.State}
    (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs)
    (inv : Inv slots.contains ⟨f,args⟩ p b c m)
    (here : phase p allow f i args b input low high c m w)
    (fresh : spent machine b c = false) (rs : Machine.Tape obs) :
    localGoal p b (source args low high p f) (phase p allow f i args b input low high) c
      (effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩ c.live.stack) ∨
    Transfer p allow f i args b input c m := by
  obtain ⟨x,n,s,spine,rfl,rfl,length,test,stack,left⟩ := here
  generalize rest : machine.rest x = pending at test
  unfold chain at test
  split at test
  · rw [rest] at left
    left
    apply popped rest rs left.leave stack length
    intro y tail timing codeOK deep resume
    exact ⟨y,n,s,tail,rfl,rfl,timing,codeOK,deep,resume⟩
  · left
    exact ret selected idx inv rest length left fresh rs
  · simp only [Bool.and_eq_true] at test
    left
    exact arm idx rest test.1.1.1 test.1.1.2 test.1.2 test.2 stack length left fresh rs
  · obtain ⟨arms,tail⟩ := Bool.and_eq_true_iff.mp test
    left
    exact casesStep selected idx inv rest arms tail stack length left fresh rs
  · obtain ⟨tag,tail⟩ := Bool.and_eq_true_iff.mp test
    rcases Bool.or_eq_true_iff.mp tag with host | extra
    · left
      exact call selected idx agree inv rest host length tail stack left fresh rs
    · exact Or.inr ⟨x,n,s,spine,_,_,_,_,_,_,rfl,rfl,rest,extra,tail,stack,left⟩
  · obtain ⟨kind,tail⟩ := Bool.and_eq_true_iff.mp test
    left
    apply Sequence.consoleStep idx rest kind left fresh rs
    intro y t after next
    rw [rest] at length
    refine ⟨y,n+1,t,spine,rfl,rfl,?_⟩
    rw [after]
    refine ⟨?_,tail,stack,next⟩
    simp only [Timing,paths] at length ⊢
    omega
  · obtain ⟨kind,tail⟩ := Bool.and_eq_true_iff.mp test
    left
    apply ordinaryStep selected idx inv rest kind left fresh rs
    intro y t after next
    refine ⟨y,n+1,t,spine,rfl,rfl,?_⟩
    rw [after]
    rw [rest] at length
    exact ⟨ordinaryTime kind length,tail,stack,next⟩

theorem checks (selected : selection p slots = true)
    (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs)
    (ok : chain p closed code = true)
    (initial : ∀ s, Calls.prepare p f args = some s → Wrapper.Pending p f args code s (fun _ => False))
    (limit : Bool) :
    Checks slots p i f code args input obs w b limit (ticks max code)
      (source args (ticks min code) (ticks max code)) := by
  refine ⟨phase p closed f i args b input (ticks min code) (ticks max code),?_,?_,?_⟩
  · intro s prep
    refine ⟨machine.start code,0,s,[],rfl,rfl,?_⟩
    rw [machine.init]
    exact ⟨by simp [Timing,ticks,pendingTicks],ok,by trivial,initial s prep⟩
  · rintro _ _ _ _ _ ⟨x,n,s,spine,rfl,_,length,_,_,left⟩
    exact smaller left length
  · intro c m w inv here fresh rs
    rcases single selected idx agree inv here fresh rs with step | direct
    · exact step
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,no,_⟩ := direct
      contradiction

def questions (p : Schema.Program) (i : Nat) : Option (Block × List Obligation) := do
  guard (selection p [i])
  let f ← p.fns[i]?
  let body ← f.body
  guard (chain p closed body)
  guard (Ceiling.scan p (ticks max body) 0 body)
  guard (Goal.goals p f).isNone
  let rows ← HostQuestions.walk p f none
  return (body,rows.mergeSort Obligation.before)

def Correct (p : Schema.Program) (i low high : Nat) (obs : Machine.Obs) :=
  ∀ f, p.fns[i]? = some f → ∀ args, Static.Admissible p f args → Goal.Requires p f args →
    ∀ input w (b : Raw.Budget), 0 < b.depth → ∀ (limit : Bool) (fuel : Nat),
      (limit = false → high ≤ b.steps ∧ 10 * high + 4 ≤ fuel) →
      satisfies p i args input obs w b fuel limit (source args low high)

theorem allGoalsCorrect {bs : List UInt8} {rows : List Obligation}
    (read : decodeAll bs = some p) (ok : questions p i = some (code,rows))
    (agreement : HostQuestions.Fixed.Agrees p obs) (proofs : Wrapper.AllGoals p rows) :
    (∀ q, Represents bs q ↔ q = p) ∧
    (∃ f, p.fns[i]? = some f ∧ f.body = some code ∧ HostQuestions.goals p f = some rows) ∧
    Correct p i (ticks min code) (ticks max code) obs := by
  simp only [questions,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.isNone_iff_eq_none,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,selected,f,idx,_,body,_,shape,_,scan,_,refused,terms,gen,rfl,rfl⟩ := ok
  have valid : ∀ g ∈ terms, g.Valid p :=
    fun g inside => proofs g ((List.mergeSort_perm _ _).mem_iff.mpr inside)
  refine ⟨uniqueAt read,⟨f,idx,body,by simp [HostQuestions.goals,refused,gen]⟩,?_⟩
  intro caller found args typed pre input w b depth limit fuel time
  rw [idx] at found
  cases found
  have start := fun s (prep : Calls.prepare p f args = some s) =>
    Wrapper.initialPending gen body valid typed pre prep
  apply functionIff.mp
  apply condition selected (List.mem_singleton_self _) idx body typed depth
    (checks selected idx agreement shape start limit)
  intro total
  exact ⟨⟨_,larger (Nat.zero_le _) scan⟩,time total⟩

omit [Meaning] in
theorem allObservations {bs : List UInt8} {rows : List Obligation}
    (read : decodeAll bs = some p) (ok : questions p i = some (code,rows)) (base : Meaning)
    (proofs : ∀ obs, @Wrapper.AllGoals (HostQuestions.Fixed.extend p obs base) p rows) :
    ∀ obs, @Correct (HostQuestions.Fixed.extend p obs base) p i (ticks min code) (ticks max code) obs :=
  fun obs =>
    letI := HostQuestions.Fixed.extend p obs base
    (allGoalsCorrect read ok (HostQuestions.Fixed.extendAgrees p obs base) (proofs obs)).2.2

#print axioms checks
#print axioms allGoalsCorrect
#print axioms allObservations
def verifyMany (p : Schema.Program) (i : Nat) (layouts : List WindowRows.Layout) :=
  (questions p i).any fun pair => pair.2.all fun g => layouts.any (LocalRules.accepts · g)

def verify (p : Schema.Program) (i : Nat) (layout : WindowRows.Layout) := verifyMany p i [layout]

def verifyLayouts (bs : List UInt8) (i : Nat) (layouts : List WindowRows.Layout) :=
  (WindowRows.decode bs).any fun p => verifyMany p i layouts

def verifyBytes (bs : List UInt8) (i : Nat) (layout : WindowRows.Layout) := verifyLayouts bs i [layout]

omit [Meaning] in
theorem certified {bs : List UInt8} {layouts : List WindowRows.Layout}
    (ok : verifyLayouts bs i layouts = true) :
    ∃ p f body rows, (∀ q, Represents bs q ↔ q = p) ∧
      p.fns[i]? = some f ∧ f.body = some body ∧ HostQuestions.goals p f = some rows ∧
      (∀ [m : Meaning], @Wrapper.AllGoals m p rows) ∧
      ∀ (base : Meaning) obs, @Correct (HostQuestions.Fixed.extend p obs base) p i (ticks min body) (ticks max body) obs := by
  obtain ⟨p,read,passed⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨⟨code,rows⟩,gen,accepted⟩ := (Option.any_eq_true ..).mp passed
  have dec : WindowRows.decode bs = Raw.decodeAll bs := by
    simp only [WindowRows.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq]
  rw [dec] at read
  have all : ∀ [m : Meaning], @Wrapper.AllGoals m p rows :=
    fun {_} g member => by
      obtain ⟨_,_,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp accepted g member)
      exact LocalRules.valid ok
  have recover := gen
  simp only [questions,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.isNone_iff_eq_none,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at gen
  obtain ⟨_,selected,f,idx,c,body,_,shape,_,scan,_,refused,terms,walk,rfl,rfl⟩ := gen
  exact ⟨p,f,c,_,uniqueAt read,idx,body,by simp [HostQuestions.goals,refused,walk],@all,
    fun base => allObservations read recover base (fun obs => @all (HostQuestions.Fixed.extend p obs base))⟩

#print axioms certified
end Makoto.S1.HostLive.StaticFlow.Sequence
