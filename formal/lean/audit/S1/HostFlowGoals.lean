import HostFlowWrapper
import HostSymbolicWP
import DataGoalSound

/-! Derive the decoded contract from the generator's own obligations for
    a checked host call returning its status. The proof uses the common
    term semantics, including old values and exclusive parameters. -/
namespace Makoto.S1.HostLive.StaticFlow.Wrapper
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {f : Func} {s out : Store}
  {args : List Full.Value} {obs : Machine.Obs} {w u : Effects.World}
  {h : Head} {rows : List Obligation} {a : Site} {t : Host.State}
  {entry : List (Option Term)} {σ τ : Sym} {n : Nat}
  {vers : List Nat} {o : Goal.Out} {ρ : Valuation} {ℓ : Nat → Nat}

variable {code : Block} {k : StmtKind} {site : Nat} {sp : Schema.Span}

/-- Keep the generated suffix, its model and the entry values together.
    The entry variables remain below the fresh name limit. -/
def Suffix (p : Schema.Program) (f : Func) (args : List Full.Value) (code : Block) (s : Store) :=
  ∃ entry n vers σ o ρ ℓ,
    HostQuestions.block p f entry none code n vers σ = some o ∧
    Sound p true o.goals ∧ Holds p f ℓ ρ σ s ∧ Base p entry (Goal.inputs args) n ρ n

theorem initialRows
    (made : HostQuestions.walk p f none = some rows) (body : f.body = some code)
    (valid : ∀ g ∈ rows, g.Valid p)
    (good : Static.Admissible p f args) (pre : Goal.Requires p f args)
    (initial : Calls.prepare p f args = some s) : Suffix p f args code s := by
  simp only [HostQuestions.walk,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at made
  obtain ⟨_,_,_,_,actual,found,one,_,σ,beginning,⟨_,state⟩,supp,x,gen,_,_,_,closed,rfl⟩ := made
  rw [body] at found
  cases found
  obtain ⟨locals,_,_,_,_,typed⟩ := Calls.prepared initial
  obtain ⟨start,past⟩ := starts' beginning (suits good) pre.1 typed (congrArg Store.locals locals)
  obtain ⟨facts,same⟩ := supposed (ρ := seed p args) supp start.facts fun c inside z shown => by
    have right := renders c.prop (v := ⟨Goal.inputs args,Goal.inputs args,.unit,fun _ => .unit⟩)
      ⟨fun l t => past l t,fun l t => past l t,fun t eq => by simp [Sym.env] at eq,
        fun i t eq => by simp [Sym.env] at eq⟩ shown
    simp only [Right,if_true] at right
    exact right.mpr (pre.2 c inside)
  have model : Holds p f (fun l => (Goal.inputs args l).children.length) (seed p args) state s :=
    ⟨start.fine,facts,by rw [same]; exact start.sim,typed,by rw [same]; exact start.long⟩
  have sound : Sound p true x.goals := by
    intro g inside _
    have member : g ∈ one ++ x.goals := List.mem_append_right _ inside
    exact Obligation.good (List.all_eq_true.mp closed g member) (valid g member)

  refine ⟨_,_,_,_,_,_,_,gen,sound,model,Nat.le_refl _,?_⟩
  intro ρ' agrees l v at'
  obtain ⟨d,_,lt,rfl⟩ := starting beginning (l := l) (a := v) (by rw [at']; rfl)
  rw [← past l _ at']
  exact (Term.sameVal (by simp [Term.low,lt]) agrees).symm

theorem nextRows (left : Suffix p f args (⟨k,site,sp⟩::code) s)
    (ready : HostLive.prepare p f s k = some a)
    (agree : a.op ∈ HostQuestions.Fixed.operations → HostQuestions.Fixed.Agrees p obs)
    (post : HostLive.Post obs a s w out u) : Suffix p f args code out := by
  obtain ⟨entry,n,vers,σ,o,ρ,ℓ,gen,sound,model,base⟩ := left
  rw [HostQuestions.block] at gen
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at gen
  obtain ⟨first,accepted,next⟩ := gen
  obtain ⟨r,ρ',τ,_,result⟩ := HostQuestions.symbolicPost accepted ready agree model post
  rw [result.next] at next
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at next
  obtain ⟨last,generated,rfl⟩ := next
  refine ⟨_,_,_,_,_,_,_,generated,sound.right,result.model,
    Nat.le_refl _,?_⟩
  exact fun _ same => base.past _ (result.same.trans (same.less (Nat.le_add_right _ _)))

def returned (s : Store) : Option Schema.Operand → Option (Full.Value × Store)
  | none => some (Full.unit,s)
  | some a => Full.readOperand s a

theorem finishAny {v : Full.Value} {arg : Option Schema.Operand}
    (left : Suffix p f args [⟨.Return arg,site,sp⟩] s)
    (kept : Goal.Kept f out) (read : returned s arg = some (v,out)) :
    Promises p f args out v := by
  obtain ⟨entry,n,vers,τ,o,ρ,ℓ,generated,good,state,base⟩ := left
  have past := base.past _ .refl
  rw [HostQuestions.block] at generated
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at generated
  obtain ⟨x,step,next⟩ := generated
  rw [HostQuestions.stmt] at step
  split at step <;> try contradiction
  cases arg with
  | none =>
    simp only [HostQuestions.action,Goal.action,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at step
    obtain ⟨gs,made,rfl⟩ := step
    have eq : o = ⟨none,[],gs,0,vers⟩ := (Option.some.inj next).symm
    subst o
    cases read
    exact promised made good state past (presents state.sim .refl kept past) (by simp)
  | some a =>
    simp only [HostQuestions.action,Goal.action,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at step
    obtain ⟨value,known,gs,made,rfl⟩ := step
    have eq : o = ⟨none,[],gs,0,vers⟩ := (Option.some.inj next).symm
    subst o
    rw [returned] at read
    obtain ⟨seen,live⟩ := readSees state.sim known .refl read
    exact promised made good state past (presents state.sim (readMoves state.sim read).2 kept past)
      fun _ eq => by cases eq; exact seesImage seen live

theorem finish {v : Full.Value} {dst : Nat}
    (left : Suffix p f args [⟨.Return (some (.Copy dst)),site,sp⟩] out)
    (kept : Goal.Kept f out) (read : Full.readOperand out (.Copy dst) = some (v,out)) :
    Promises p f args out v := finishAny left kept read

omit [Meaning] in
private theorem keptAtStart (first : Calls.prepare p f args = some s) : Goal.Kept f s := by
  obtain ⟨locals,count,_,live,_,_⟩ := Calls.prepared first
  intro l exclusiveAt
  obtain ⟨param,idx,_⟩ := (Option.any_eq_true ..).mp exclusiveAt
  have lt : l < args.length := by
    rw [count]
    exact List.getElem?_eq_some_iff.mp idx |>.choose
  simp only [Goal.slot,locals,List.getElem?_append_left lt,
    List.getElem?_eq_getElem lt,Option.getD_some]
  exact live _ (List.getElem_mem lt)

omit [Meaning] in
private theorem keptAfter (prev : Goal.Kept f s)
    (wrote : Written s a.dst a.slot a.old t out) : Goal.Kept f out := by
  intro l exclusiveAt
  by_cases status : l = a.dst
  · simp [Goal.slot,status,wrote.status,wrote.statusLive]
  by_cases buffer : a.slot = some l
  · simp [Goal.slot,wrote.buffer l buffer,wrote.bufferLive]
  simpa only [Goal.slot,wrote.other l status buffer] using prev l exclusiveAt

theorem walked
    (made : HostQuestions.walk p f none = some rows) (body : f.body = some h.body)
    (valid : ∀ g ∈ rows, g.Valid p)
    (agree : a.op ∈ HostQuestions.Fixed.operations → HostQuestions.Fixed.Agrees p obs)
    (good : Static.Admissible p f args) (pre : Goal.Requires p f args)
    (initial : Calls.prepare p f args = some s)
    (ready : HostLive.prepare p f s h.kind = some a)
    (post : HostLive.Post obs a s w out u)
    (wrote : Written s a.dst a.slot a.old t out) (sameDst : a.dst = h.dst) :
    Goal.Promises p f args out (number t.status .I64) := by
  have left := initialRows made body valid good pre initial
  have tail := nextRows left ready agree post
  have read : Full.readOperand out (.Copy h.dst) = some (number t.status .I64,out) := by
    rw [← sameDst]
    simp [Full.readOperand,Full.load,Full.locate,Full.resolve,Full.get,wrote.status,
      wrote.statusLive,Full.numberFree,guard]
  exact finish tail (keptAfter (keptAtStart initial) wrote) read

/-- Select precisely the unprojected host rule of HostQuestions.goals.
    Check both the shape of the body and the actual generator path. -/
def questions (p : Schema.Program) (i : Nat) : Option (List Obligation) := do
  guard (selection p [i])
  let f ← p.fns[i]?
  let body ← f.body
  let _ ← recognize p body
  guard (Goal.goals p f).isNone
  let rows ← HostQuestions.walk p f none
  return rows.mergeSort Obligation.before

omit [Meaning] in
theorem matchesGenerator {i : Nat} (ok : questions p i = some rows) :
    ∃ f h unsorted, selection p [i] = true ∧ p.fns[i]? = some f ∧
      f.body = some h.body ∧ recognize p h.body = some h ∧
      HostQuestions.walk p f none = some unsorted ∧ rows = unsorted.mergeSort Obligation.before ∧
      HostQuestions.goals p f = some rows := by
  simp only [questions,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.isNone_iff_eq_none,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,selected,f,idx,code,body,h,shape,_,refused,terms,gen,rfl⟩ := ok
  obtain ⟨rfl,_,_⟩ := parts shape
  exact ⟨f,h,terms,selected,idx,body,shape,gen,rfl,
    by simp [HostQuestions.goals,refused,gen]⟩

def AllGoals (p : Schema.Program) (rows : List Obligation) :=
  ∀ g ∈ rows, g.Valid p

def source (args : List Full.Value) : Machine.VC.Contract :=
  fun p f c m _ v => c.ticks = 2 ∧ Goal.Promises p f args m.live.store v

def Correct (p : Schema.Program) (i : Nat) (obs : Machine.Obs) :=
  ∀ f, p.fns[i]? = some f → ∀ args, Static.Admissible p f args → Goal.Requires p f args →
  ∀ input w (b : Raw.Budget), 0 < b.depth → ∀ (limit : Bool) (fuel : Nat),
    (limit = false → 2 ≤ b.steps ∧ 24 ≤ fuel) →
    Machine.VC.satisfies p i args input obs w b fuel limit (source args)

theorem allGoalsCorrect {bs : List UInt8} {i : Nat} (read : decodeAll bs = some p)
    (ok : questions p i = some rows) (agreement : HostQuestions.Fixed.Agrees p obs)
    (proofs : AllGoals p rows) :
    (∀ q, Represents bs q ↔ q = p) ∧ Correct p i obs := by
  obtain ⟨f,h,terms,selected,idx,body,shape,gen,rfl,_⟩ := matchesGenerator ok
  have valid : ∀ g ∈ terms, g.Valid p :=
    fun g inside => proofs g ((List.mergeSort_perm _ _).mem_iff.mpr inside)
  refine ⟨uniqueAt read,?_⟩
  intro caller found args typed pre input w b depth limit fuel time
  rw [idx] at found
  cases found
  have result := (satisfiesFromBytes (input := input) (obs := obs) (w := w)
    read selected (List.mem_singleton_self _) idx body shape typed depth time).2
  apply consequence idx result
  rintro c m u v ⟨ticks,t,⟨s,a,initial,ready,dst,_,post,safe,_⟩,rfl⟩
  exact ⟨ticks,walked gen body valid (fun _ => agreement) typed pre initial ready post safe.store dst⟩

omit [Meaning] in
theorem allObservations {bs : List UInt8} {i : Nat} (read : decodeAll bs = some p)
    (ok : questions p i = some rows) (base : Meaning)
    (proofs : ∀ obs, @AllGoals (HostQuestions.Fixed.extend p obs base) p rows) :
    ∀ obs, @Correct (HostQuestions.Fixed.extend p obs base) p i obs :=
  fun obs =>
    letI := HostQuestions.Fixed.extend p obs base
    (allGoalsCorrect read ok (HostQuestions.Fixed.extendAgrees p obs base) (proofs obs)).2

#print axioms walked
#print axioms matchesGenerator
#print axioms allGoalsCorrect
#print axioms allObservations
