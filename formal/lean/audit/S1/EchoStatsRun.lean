import EchoStatsCreate

/-! Both entries use the same decoded program as the generated questions.
    For a write, evaluate the four actual final claims on the incoming and
    outgoing pair and both incoming words. No assignment to earlier internal
    variables is needed to interpret these clauses. -/
namespace Makoto.S1.HostLive.StaticFlow.StatsRun
open Schema Raw Full Goal Goal.Package
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

variable {p : Schema.Program} {g : Func} {args : List Full.Value}
  {rows : EchoStats.Rows} {t : Store} {v : Full.Value}

theorem Runs.map {i cost : Nat} {P Q : Store → Full.Value → Prop}
    (done : Runs p i args cost P) (more : ∀ t v, P t v → Q t v) :
    Runs p i args cost Q := by
  intro input obs w b depth limit n enough
  obtain ⟨pos,f,c,s,idx,start,prep,exec⟩ := done input obs w b depth limit n enough
  refine ⟨pos,f,c,s,idx,start,prep,?_⟩
  intro tape
  specialize exec tape
  dsimp only at exec ⊢
  split at exec
  · exact exec
  · exact ⟨exec.1,more _ _ exec.2⟩

def returns (rows : EchoStats.Rows) : List Term :=
  (rows.drop 6).map fun q => q.goal.claim

def valuation (args : List Full.Value) (t : Store) : Valuation
  | .free 25 _ => image (slot t 0)
  | .free i _ => Goal.inputs args i
  | .bound _ => .unit

def Writes [Meaning] (p : Schema.Program) (g : Func) (rows : EchoStats.Rows)
    (args : List Full.Value) (t : Store) (v : Full.Value) : Prop :=
  Updated p g args t v ∧ ∀ q ∈ returns rows, q.holds p (valuation args t)

private theorem writes [Meaning] (decl : Counter.declared EchoLock.layout 2 g = true)
    (claims : returns rows = PairQuestions.post EchoLock.layout (EchoStats.pair 0)
      (EchoStats.pair 25) (EchoStats.word 1) (EchoStats.word 2))
    (done : Updated p g args t v) : Writes p g rows args t v := by
  refine ⟨done,?_⟩
  rw [claims]
  obtain ⟨_,result,_,r,s,x,y,rfl,_,_,_,_,root⟩ := done
  have field : slot t 0 = StatsRefinement.value EchoLock.layout (min (r+x) EchoLock.Record.top)
      (min (s+y) (min (r+x) EchoLock.Record.top)) := by rw [slot,root]; rfl
  refine (PairQuestions.matchesPost (v := v) (r := r) (s := s) (a := x) (b := y)
    decl field ?_ ?_ ?_ ?_).mpr result
  all_goals simp [EchoStats.pair,EchoStats.word,valuation,Goal.inputs,Counter.args,field,
    StatsRefinement.value,image,label,number]

private theorem fromRows (ok : EchoLock.Record.accept p g = true)
    (made : PairQuestions.goals p g = some rows) : slotKinds 3 g.locals = true := by
  obtain ⟨base,_⟩ := EchoLock.Record.check ok
  have missing : StatsConstructor.plan p g = none := by
    cases eq : StatsConstructor.plan p g with
    | none => rfl
    | some c =>
      have empty := (StatsConstructor.checked eq).params
      rw [base.params] at empty
      contradiction
  have no : PairQuestions.constructor p g = none := by
    simp [PairQuestions.constructor,StatsConstructor.goals,missing]
  apply slotKindsPlain
  cases eq : g.locals.all (fun d => !d.ghost) with
  | true => rfl
  | false =>
    simp [PairQuestions.goals,no,PairQuestions.counters,eq,guard] at made
    contradiction

/-- The same rows control both the entry checks and the actual return
    claims. Three and twenty-four are sufficient bounds, with depth one. -/
structure Bundle (p : Schema.Program) : Prop where
  questions : EchoStats.Bundle p
  constructorRun : ∃ f, p.fns[15]? = some f ∧ f.params = [] ∧
    ∀ [m : Meaning], Runs p 15 [] 3 (@Constructed m p f)
  updateRun : ∃ f rows, p.fns[16]? = some f ∧ PairQuestions.goals p f = some rows ∧
    EchoStats.labels rows = EchoStats.recordLabels ∧
    ∀ [m : Meaning], (∀ q ∈ rows, @Obligation.Valid m p q.goal) ∧
      ∀ args, Static.Admissible p f args → Runs p 16 args 24 (@Writes m p f rows args)

def verify (p : Schema.Program) : Bool :=
  EchoStats.verify p &&
  p.fns[15]?.any (construct p) &&
  p.fns[16]?.any fun f => EchoLock.Record.accept p f &&
    (PairQuestions.goals p f).any fun rows =>
      decide (returns rows = PairQuestions.post EchoLock.layout (EchoStats.pair 0)
        (EchoStats.pair 25) (EchoStats.word 1) (EchoStats.word 2))

theorem verified (ok : verify p = true) : Bundle p := by
  simp only [verify,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨original,f,idx,built⟩,g,fn,yes,rs,made,claims⟩ := ok
  have proof := EchoStats.verified original
  refine ⟨proof,?_,?_⟩
  · obtain ⟨h,qs,also,_,goals,_,valid⟩ := proof.constructorRows
    rw [idx] at also
    cases also
    have copy := built
    simp only [construct,Option.any_eq_true] at copy
    obtain ⟨_,plan,_⟩ := copy
    exact ⟨f,idx,(StatsConstructor.checked plan).params,fun {_} => create idx built goals valid⟩
  · obtain ⟨h,qs,also,_,goals,labels,valid⟩ := proof.update
    rw [fn] at also
    cases also
    rw [made] at goals
    cases goals
    obtain ⟨_,decl,_⟩ := EchoLock.Record.check yes
    exact ⟨g,rs,fn,made,labels,fun {_} => ⟨valid,fun _ admissible =>
      (update fn yes (fromRows yes made) admissible).map fun _ _ => writes decl claims⟩⟩

def verifyBytes (bs : List UInt8) := (WindowRows.decode bs).any verify

theorem checked {bs : List UInt8} (ok : verifyBytes bs = true) :
    ∃ p, decodeAll bs = some p ∧ (∀ q, Represents bs q ↔ q = p) ∧ Bundle p := by
  obtain ⟨p,read,yes⟩ := (Option.any_eq_true ..).mp ok
  have decoded : decodeAll bs = some p := by
    simpa only [WindowRows.decode,decodeAll,decodeAt,packQuickEq] using read
  exact ⟨p,decoded,uniqueAt decoded,verified yes⟩

#print axioms checked
#print axioms verified
end Makoto.S1.HostLive.StaticFlow.StatsRun
