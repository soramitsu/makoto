import HostFlowKept
import HostFlowTiming
import HostLocalRules
import HostArmSuffix
import HostArmAction

/-! Host operations interleaved with local statements. A terminal
    conditional chooses one of two returning subtrees. Tick bounds
    count the shortest and longest such paths. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def source [Meaning] (args : List Full.Value) (low high : Nat) : Contract :=
  fun p f c m _ v => low ≤ c.ticks ∧ c.ticks ≤ high ∧ Goal.Promises p f args m.live.store v

variable {p : Schema.Program} {f : Func} {args : List Full.Value} {spine : Raw.Spine Window}
  {i n low high : Nat} {x : Window} {s : Store} {b : Raw.Budget}
  {w : Effects.World} {obs : Machine.Obs} {input : Calls.Oracle}
  {k : StmtKind} {site : Nat} {sp : Schema.Span} {slots : List Nat}
  {code : Block}

def phase [Meaning] (p : Schema.Program) (f : Func) (i : Nat) (args : List Full.Value)
    (b : Raw.Budget) (input : Calls.Oracle) (low high : Nat) : Continue Window :=
  fun c m _ => ∃ x n s spine, c = pos i x n spine ∧ m = Calls.boot f i s b input ∧
    Timing low high n (machine.rest x) ∧ chain p (machine.rest x) = true ∧
    Wrapper.Suffix p f args (machine.rest x) s

variable [Meaning]

private theorem call (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs)
    (inv : Inv slots.contains ⟨f,args⟩ p b (pos i x n spine) (Calls.boot f i s b input))
    {d j : Nat} {xs : List Arg}
    (rest : machine.rest x = ⟨.Call (some d) (.Fn j) xs [],site,sp⟩::code)
    (tag : Machine.marked p (.Call (some d) (.Fn j) xs []) = true)
    (length : Timing low high n (machine.rest x)) (tail : chain p code = true)
    (left : Wrapper.Suffix p f args (machine.rest x) s)
    (fresh : spent machine b (pos i x n spine) = false) (rs : Machine.Tape obs) :
    localGoal p b (source args low high p f) (phase p f i args b input low high) (pos i x n spine)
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
  have model := Wrapper.nextRows left prepared (fun _ => agree) complete
  have ctrl : Raw.step machine p b {} (pos i x n spine) =
      ⟨.next,.running,pos i next (n+1) spine⟩ :=
    Machine.hostControl (stack := spine) rfl found pass (time found fresh)
  simp only [show (pos i x n spine).live.stack = .block x :: spine from rfl,effectAt,found]
  change localGoal _ _ _ _ _ (Machine.perform p ⟨Calls.boot f i s b input,w,rs⟩ (.Call (some d) (.Fn j) xs []))
  rw [Machine.host pass done]
  simp only [localGoal,ctrl]
  refine ⟨next,n+1,out,spine,rfl,rfl,?_,by rw [after]; exact tail,by rw [after]; exact model⟩
  rw [after]
  simp only [Timing,ticks] at length ⊢
  omega

private theorem ret (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (inv : Inv slots.contains ⟨f,args⟩ p b (pos i x n spine) (Calls.boot f i s b input))
    {arg : Option Schema.Operand} (rest : machine.rest x = [⟨.Return arg,site,sp⟩])
    (length : Timing low high n (machine.rest x))
    (left : Wrapper.Suffix p f args (machine.rest x) s)
    (fresh : spent machine b (pos i x n spine) = false) (rs : Machine.Tape obs) :
    localGoal p b (source args low high p f) (phase p f i args b input low high) (pos i x n spine)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (pos i x n spine).live.stack) := by
  obtain ⟨next,found,_⟩ := unroll rest
  rw [rest] at length left
  simp only [show (pos i x n spine).live.stack = .block x :: spine from rfl,effectAt,found]
  change localGoal _ _ _ _ _ (Machine.ordinary _ (Calls.perform _ _ _))
  rcases returnAction (s := s) (b := b) (input := input) (o := arg) idx with bad | ⟨v,t,read,run⟩
  · rw [bad]
    exact fun named => named.1 rfl
  have valid := Wrapper.finishAny left (keptOnReturn selected idx inv found run fresh) read
  rw [run]
  have enough : ¬ n+1 > b.steps := by have := time found fresh; omega
  refine ⟨?_,?_,valid⟩
  all_goals
    simp only [Timing,ticks] at length
    simp [pos,Raw.step,Raw.dispatch,found,Raw.fetch,Raw.locking,enough,Raw.plan,Raw.act]
    omega

private theorem arm (idx : p.fns[i]? = some f)
    {cond : Schema.Operand} {yes no : Block}
    (rest : machine.rest x = [⟨.If cond yes no,site,sp⟩]) (quiet : Goal.stays cond = true)
    (one : chain p yes = true) (two : chain p no = true)
    (length : Timing low high n (machine.rest x))
    (left : Wrapper.Suffix p f args (machine.rest x) s)
    (fresh : spent machine b (pos i x n spine) = false) (rs : Machine.Tape obs) :
    localGoal p b (source args low high p f) (phase p f i args b input low high) (pos i x n spine)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (pos i x n spine).live.stack) := by
  obtain ⟨next,found,_⟩ := unroll rest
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
  refine ⟨choose v length,?_,Wrapper.armSuffix left read⟩
  unfold taken
  split <;> assumption

theorem checks (selected : selection p slots = true)
    (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs)
    (ok : chain p code = true)
    (initial : ∀ s, Calls.prepare p f args = some s → Wrapper.Suffix p f args code s)
    (limit : Bool) :
    Checks slots p i f code args input obs w b limit (ticks max code)
      (source args (ticks min code) (ticks max code)) := by
  refine ⟨phase p f i args b input (ticks min code) (ticks max code),?_,?_,?_⟩
  · intro s prep
    refine ⟨machine.start code,0,s,[],rfl,rfl,?_⟩
    rw [machine.init]
    exact ⟨by simp [Timing],ok,initial s prep⟩
  · rintro _ _ _ _ _ ⟨x,n,s,spine,rfl,_,length,test,_⟩
    exact smaller test length
  · rintro _ _ _ inv ⟨x,n,s,spine,rfl,rfl,length,test,left⟩ fresh rs
    generalize rest : machine.rest x = pending at test
    unfold chain at test
    split at test
    · exact ret selected idx inv rest length left fresh rs
    · simp only [Bool.and_eq_true] at test
      exact arm idx rest test.1.1 test.1.2 test.2 length left fresh rs
    · obtain ⟨tag,tail⟩ := Bool.and_eq_true_iff.mp test
      exact call selected idx agree inv rest tag length tail left fresh rs
    · obtain ⟨kind,tail⟩ := Bool.and_eq_true_iff.mp test
      apply ordinaryStep selected idx inv rest kind left fresh rs
      intro y t after next
      refine ⟨y,n+1,t,spine,rfl,rfl,?_⟩
      rw [after]
      rw [rest] at length
      exact ⟨ordinaryTime kind length,tail,next⟩
    · contradiction

def questions (p : Schema.Program) (i : Nat) : Option (Block × List Obligation) := do
  guard (selection p [i])
  let f ← p.fns[i]?
  let body ← f.body
  guard (chain p body)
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
    Wrapper.initialRows gen body valid typed pre prep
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
