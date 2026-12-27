import HostWindowRows

/-! Straight-line status-returning host code. One symbolic suffix and
    the readable last destination suffice at every machine position.
    There is no bound here on the number of calls or on reply choices. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def chain (p : Schema.Program) : Option Nat → Block → Bool
  | some prev,[⟨.Return (some (.Copy d)),_,_⟩] => d == prev
  | _,⟨.Call (some d) (.Fn j) xs [],_,_⟩::rest =>
    Machine.marked p (.Call (some d) (.Fn j) xs []) && chain p (some d) rest
  | _,_ => false

def pos (i : Nat) (x : Window) (n : Nat) : Raw.Config Window :=
  ⟨⟨i,[.block x],false,false⟩,[],n⟩

def readAt (s : Store) (last : Option Nat) :=
  ∀ d, last = some d → ∃ z : Int, Full.readOperand s (.Copy d) = some (number z .I64,s)

def source [Meaning] (args : List Full.Value) (len : Nat) : Contract :=
  fun p f c m _ v => c.ticks = len ∧ Goal.Promises p f args m.live.store v

variable {p : Schema.Program} {f : Func} {args : List Full.Value}
  {i n len : Nat} {x y : Window} {s : Store} {b : Raw.Budget}
  {w : Effects.World} {obs : Machine.Obs} {input : Calls.Oracle}
  {k : StmtKind} {site : Nat} {sp : Schema.Span} {slots : List Nat}
  {last : Option Nat} {code : Block}

def phase [Meaning] (p : Schema.Program) (f : Func) (i : Nat) (args : List Full.Value)
    (b : Raw.Budget) (input : Calls.Oracle) (len : Nat) : Continue Window :=
  fun c m _ => ∃ x n s last, c = pos i x n ∧ m = Calls.boot f i s b input ∧
    n + (machine.rest x).length = len ∧ chain p last (machine.rest x) = true ∧
    readAt s last ∧ Wrapper.Suffix p f args (machine.rest x) s

theorem unroll (rest : machine.rest x = ⟨k,site,sp⟩::code) :
    ∃ y, machine.fetch x = some (⟨k,site,sp⟩,y) ∧ machine.rest y = code := by
  have eq := machine.current x
  rw [rest,uncons] at eq
  obtain ⟨⟨a,y⟩,ok,r⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨y,by rw [ok,show a = _ from (Prod.mk.inj r).1],(Prod.mk.inj r).2⟩

theorem time (found : machine.fetch x = some (⟨k,site,sp⟩,y))
    (fresh : spent machine b (pos i x n) = false) : n < b.steps := by
  simp [spent,pos,found] at fresh
  omega

theorem checked (selected : selection p slots = true)
    (inv : Inv slots.contains ⟨f,args⟩ p b (pos i x n) (Calls.boot f i s b input))
    (found : machine.fetch x = some (⟨k,site,sp⟩,y)) (tag : Machine.marked p k = true)
    (fresh : spent machine b (pos i x n) = false) (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ g a, Machine.check p (Calls.boot f i s b input) k = some (g,a) := by
  have progress := advance (f := f) (closedCalls selected) inv fresh w rs
  cases pass : Machine.check p (Calls.boot f i s b input) k with
  | some pair => exact ⟨pair.1,pair.2,rfl⟩
  | none =>
    simp only [pos,effectAt,found] at progress
    simp [Machine.perform,Machine.engine,tag,pass,Checked,Static.Named] at progress

variable [Meaning]

private theorem call (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs)
    (inv : Inv slots.contains ⟨f,args⟩ p b (pos i x n) (Calls.boot f i s b input))
    {d j : Nat} {xs : List Arg}
    (rest : machine.rest x = ⟨.Call (some d) (.Fn j) xs [],site,sp⟩::code)
    (tag : Machine.marked p (.Call (some d) (.Fn j) xs []) = true)
    (length : n + (machine.rest x).length = len) (tail : chain p (some d) code = true)
    (left : Wrapper.Suffix p f args (machine.rest x) s)
    (fresh : spent machine b (pos i x n) = false) (rs : Machine.Tape obs) :
    localGoal p b (source args len p f) (phase p f i args b input len) (pos i x n)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (pos i x n).live.stack) := by
  obtain ⟨next,found,after⟩ := unroll rest
  obtain ⟨g,a,pass⟩ := checked selected inv found tag fresh w rs
  obtain ⟨slot,prepared,_⟩ := Machine.checked pass
  change p.fns[i]? = some g at slot
  rw [idx] at slot
  cases slot
  obtain ⟨out,u,done⟩ := Machine.admitted pass rs w
  have complete := (exactStep prepared).mp ⟨_,done⟩
  have safe := HostLive.safe prepared done
  rw [rest] at length left
  have model := Wrapper.nextRows left prepared (fun _ => agree) complete safe.store
  have ctrl : Raw.step machine p b {} (pos i x n) =
      ⟨.next,.running,pos i next (n+1)⟩ :=
    Machine.hostControl (stack := []) rfl found pass (time found fresh)
  simp only [show (pos i x n).live.stack = [.block x] from rfl,effectAt,found]
  change localGoal _ _ _ _ _ (Machine.perform p ⟨Calls.boot f i s b input,w,rs⟩ (.Call (some d) (.Fn j) xs []))
  rw [Machine.host pass done]
  simp only [localGoal,ctrl]
  refine ⟨next,n+1,out,some d,rfl,rfl,?_,by rw [after]; exact tail,?_,by rw [after]; exact model⟩
  · rw [after]
    simp only [List.length_cons] at length
    omega
  · intro e eq
    obtain ⟨_,_,link,_⟩ := Machine.called pass
    simp only [StmtKind.Call.injEq,Option.some.injEq] at link
    rw [← Option.some.inj eq,link.1]
    exact ⟨(Host.applyReply a.call a.initial (rs 0 a).val).status,by simp [Full.readOperand,Full.load,Full.locate,Full.resolve,Full.get,
      safe.store.status,safe.store.statusLive,Full.numberFree,guard]⟩

private theorem ret (idx : p.fns[i]? = some f) {d : Nat}
    (rest : machine.rest x = [⟨.Return (some (.Copy d)),site,sp⟩])
    (length : n + (machine.rest x).length = len) (read : readAt s (some d))
    (left : Wrapper.Suffix p f args (machine.rest x) s)
    (fresh : spent machine b (pos i x n) = false) (rs : Machine.Tape obs) :
    localGoal p b (source args len p f) (phase p f i args b input len) (pos i x n)
      (effectAt machine (Machine.engine obs) p f ⟨Calls.boot f i s b input,w,rs⟩
        (pos i x n).live.stack) := by
  obtain ⟨next,found,_⟩ := unroll rest
  obtain ⟨z,back⟩ := read d rfl
  rw [rest] at length left
  have valid := Wrapper.finish left back
  have run : Calls.perform p (Calls.boot f i s b input) (.Return (some (.Copy d))) =
      .ok {data := Calls.boot f i s b input,result := some (number z .I64)} := by
    simp only [Calls.perform,Calls.boot,bindOk,mustOk,reqOk,back]
    exact ⟨f,idx,(),rfl,_,rfl,rfl⟩
  have enough : ¬ n+1 > b.steps := by have := time found fresh; omega
  simp only [show (pos i x n).live.stack = [.block x] from rfl,effectAt,found]
  change localGoal _ _ _ _ _ (Machine.ordinary _ (Calls.perform _ _ _))
  rw [run]
  refine ⟨?_,valid⟩
  simpa [pos,Raw.step,Raw.dispatch,found,Raw.fetch,Raw.locking,enough,Raw.plan,Raw.act] using length

theorem checks (selected : selection p slots = true)
    (idx : p.fns[i]? = some f)
    (agree : HostQuestions.Fixed.Agrees p obs)
    (ok : chain p none code = true)
    (initial : ∀ s, Calls.prepare p f args = some s → Wrapper.Suffix p f args code s)
    (limit : Bool) :
    Checks slots p i f code args input obs w b limit code.length (source args code.length) := by
  refine ⟨phase p f i args b input code.length,?_,?_,?_⟩
  · intro s prep
    refine ⟨machine.start code,0,s,none,rfl,rfl,?_,?_,fun _ eq => by contradiction,?_⟩
    all_goals rw [machine.init]
    · exact Nat.zero_add _
    · exact ok
    · exact initial s prep
  · rintro _ _ _ _ _ ⟨x,n,s,last,rfl,_,length,test,_⟩
    change n < code.length
    cases e : machine.rest x with
    | nil => simp [e,chain] at test
    | cons st tail => rw [e,List.length_cons] at length; omega
  · rintro _ _ _ inv ⟨x,n,s,last,rfl,rfl,length,test,read,left⟩ fresh rs
    generalize rest : machine.rest x = pending at test
    unfold chain at test
    split at test
    · rename_i d _ _ prev
      have eq := beq_iff_eq.mp test
      subst_vars
      exact ret idx rest length read left fresh rs
    · obtain ⟨tag,tail⟩ := Bool.and_eq_true_iff.mp test
      exact call selected idx agree inv rest tag length tail left fresh rs
    · contradiction

def questions (p : Schema.Program) (i : Nat) : Option (Block × List Obligation) := do
  guard (selection p [i])
  let f ← p.fns[i]?
  let body ← f.body
  guard (chain p none body)
  guard (Ceiling.scan p 1 0 body)
  guard (Goal.goals p f).isNone
  let rows ← HostQuestions.walk p f none
  return (body,rows.mergeSort Obligation.before)

def Correct (p : Schema.Program) (i len : Nat) (obs : Machine.Obs) :=
  ∀ f, p.fns[i]? = some f → ∀ args, Static.Admissible p f args → Goal.Requires p f args →
    ∀ input w (b : Raw.Budget), 0 < b.depth → ∀ (limit : Bool) (fuel : Nat),
      (limit = false → len ≤ b.steps ∧ 10 * len + 4 ≤ fuel) →
      satisfies p i args input obs w b fuel limit (source args len)

theorem allGoalsCorrect {bs : List UInt8} {rows : List Obligation}
    (read : decodeAll bs = some p) (ok : questions p i = some (code,rows))
    (agreement : HostQuestions.Fixed.Agrees p obs) (proofs : Wrapper.AllGoals p rows) :
    (∀ q, Represents bs q ↔ q = p) ∧
    (∃ f, p.fns[i]? = some f ∧ f.body = some code ∧ HostQuestions.goals p f = some rows) ∧
    Correct p i code.length obs := by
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
  exact ⟨⟨1,larger (Nat.zero_le _) scan⟩,time total⟩

omit [Meaning] in
theorem allObservations {bs : List UInt8} {rows : List Obligation}
    (read : decodeAll bs = some p) (ok : questions p i = some (code,rows)) (base : Meaning)
    (proofs : ∀ obs, @Wrapper.AllGoals (HostQuestions.Fixed.extend p obs base) p rows) :
    ∀ obs, @Correct (HostQuestions.Fixed.extend p obs base) p i code.length obs :=
  fun obs =>
    letI := HostQuestions.Fixed.extend p obs base
    (allGoalsCorrect read ok (HostQuestions.Fixed.extendAgrees p obs base) (proofs obs)).2.2

#print axioms checks
#print axioms allGoalsCorrect
#print axioms allObservations

def verify (p : Schema.Program) (i : Nat) (layout : WindowRows.Layout) :=
  (questions p i).any fun pair => pair.2.all (WindowRows.accepts layout)

def verifyBytes (bs : List UInt8) (i : Nat) (layout : WindowRows.Layout) :=
  (WindowRows.decode bs).any fun p => verify p i layout

omit [Meaning] in
theorem certified {bs : List UInt8} {layout : WindowRows.Layout}
    (ok : verifyBytes bs i layout = true) :
    ∃ p f body rows, (∀ q, Represents bs q ↔ q = p) ∧
      p.fns[i]? = some f ∧ f.body = some body ∧ HostQuestions.goals p f = some rows ∧
      (∀ [m : Meaning], @Wrapper.AllGoals m p rows) ∧
      ∀ (base : Meaning) obs, @Correct (HostQuestions.Fixed.extend p obs base) p i body.length obs := by
  obtain ⟨p,read,passed⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨⟨code,rows⟩,gen,accepted⟩ := (Option.any_eq_true ..).mp passed
  have dec : WindowRows.decode bs = Raw.decodeAll bs := by
    simp only [WindowRows.decode,Raw.decodeAll,Raw.decodeAt,Raw.packQuickEq]
  rw [dec] at read
  have all : ∀ [m : Meaning], @Wrapper.AllGoals m p rows :=
    fun {_} g member => WindowRows.valid (List.all_eq_true.mp accepted g member)
  have recover := gen
  simp only [questions,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.isNone_iff_eq_none,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at gen
  obtain ⟨_,selected,f,idx,c,body,_,shape,_,scan,_,refused,terms,walk,rfl,rfl⟩ := gen
  exact ⟨p,f,c,_,uniqueAt read,idx,body,by simp [HostQuestions.goals,refused,walk],@all,
    fun base => allObservations read recover base (fun obs => @all (HostQuestions.Fixed.extend p obs base))⟩

#print axioms certified
end Makoto.S1.HostLive.StaticFlow.Sequence
