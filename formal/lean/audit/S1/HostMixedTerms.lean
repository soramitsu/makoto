import HostMixedRows

/-! Preserve the row at every source index, including empty rows. The
    same construction works for bodies, specification functions, lemmas
    and tagged example questions in their original declaration order. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

structure Series {α β : Type} (xs : List α) (emit : α → Option β)
    (good : β → Prop) (ys : List β) : Prop where
  generated : xs.mapM emit = some ys
  size : ys.length = xs.length
  indexed : ∀ (i : Nat) x, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ emit x = some y
  valid : ∀ y ∈ ys, good y

theorem series {α β : Type} {xs : List α} {emit : α → Option β} {good : β → Prop}
    (source : ∀ x ∈ xs, ∃ y, emit x = some y ∧ good y) :
    ∃ ys, Series xs emit good ys := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,by simp,by simp⟩
  | cons head xs ih =>
    obtain ⟨y,first,ok⟩ := source head List.mem_cons_self
    obtain ⟨ys,tail⟩ := ih fun x mem => source x (List.mem_cons_of_mem _ mem)
    refine ⟨y :: ys,by simp [List.mapM_cons,first,tail.generated],by simp [tail.size],?_,?_⟩
    · intro i x slot
      cases i with
      | zero =>
        cases Option.some.inj slot
        exact ⟨y,rfl,first⟩
      | succ i => exact tail.indexed i x slot
    intro z mem
    rcases List.mem_cons.mp mem with rfl|more
    · exact ok
    exact tail.valid z more

def bodies (p : Schema.Program) :=
  p.fns.zipIdx.filter fun (f,_) => f.body.isSome

def issued (p : Schema.Program) (entry : Func × Nat) :=
  (EchoProgram.picked p entry.1).map fun gs => (entry.2,gs)

structure Packet where
  functions : Tls.Rows
  specs : List (List SpecQuestions.Question)
  lemmas : List (List Obligation)
  examples : Tls.Examples

def generate (p : Schema.Program) : Option Packet := do
  let functions ← (bodies p).mapM (issued p)
  let specs ← (List.range p.specFns.length).mapM (SpecQuestions.goals p)
  let lemmas ← (List.range p.lemmas.length).mapM (LemmaQuestions.goals p)
  let examples ← p.examples.mapM (ExampleGoals.transcript p)
  return ⟨functions,specs,lemmas,examples⟩

structure Ordered [Meaning] (p : Schema.Program) (t : Packet) : Prop where
  body : Series (bodies p) (issued p) (fun row => Wrapper.AllGoals p row.2) t.functions
  spec : Series (List.range p.specFns.length) (SpecQuestions.goals p)
    (fun qs => ∀ q ∈ qs, q.obligation.Valid p) t.specs
  lemmaRows : Series (List.range p.lemmas.length) (LemmaQuestions.goals p)
    (Wrapper.AllGoals p) t.lemmas
  ex : Series p.examples (ExampleGoals.transcript p)
    (fun gs => ∀ ρ r, r ∈ gs → r.2.holds p ρ) t.examples

variable [Meaning] {p : Schema.Program} {t : Packet} {i : Nat} {f : Func}

theorem exampleRow (ok : ExampleGoals.TranscriptVerified p) {e : Schema.Example}
    (inside : e ∈ p.examples) : ∃ gs, ExampleGoals.transcript p e = some gs ∧
      ∀ ρ r, r ∈ gs → r.2.holds p ρ := by
  obtain ⟨ds,q,first,valid⟩ := ok e inside
  let gs := ds ++ q.questions.map fun a => (ExampleGoals.Kind.example,a)
  have gen : ExampleGoals.transcript p e = some gs := by
    simp [ExampleGoals.transcript,first,gs]
  refine ⟨gs,gen,?_⟩
  intro ρ
  obtain ⟨_,_,same,truth⟩ := ExampleGoals.transcriptMeaning (ρ := ρ) gen
  cases Option.some.inj (first.symm.trans same)
  exact truth.mpr (valid ρ)

theorem build (checked : Functions p)
    (decl : HostReserve.VC.Package.TranscriptDeclarations p) : ∃ result, Ordered p result := by
  have fn : ∃ rows, Series (bodies p) (issued p) (fun row => Wrapper.AllGoals p row.2) rows := by
    apply series
    rintro ⟨g,j⟩ inside
    obtain ⟨hit,body⟩ := List.mem_filter.mp inside
    obtain ⟨gs,gen,ok⟩ := checked j g (List.mk_mem_zipIdx_iff_getElem?.mp hit) body
    exact ⟨(j,gs),by simp [issued,gen],ok⟩
  obtain ⟨fs,rows⟩ := fn
  obtain ⟨specs,qs⟩ := series (xs := List.range p.specFns.length)
    (emit := SpecQuestions.goals p) (good := fun gs => ∀ q ∈ gs, q.obligation.Valid p)
    (fun i h => decl.1 i (List.mem_range.mp h))
  obtain ⟨lemmas,laws⟩ := series (xs := List.range p.lemmas.length)
    (emit := LemmaQuestions.goals p) (good := Wrapper.AllGoals p)
    (fun i h => decl.2.1 i (List.mem_range.mp h))
  obtain ⟨ex,cases⟩ := series (xs := p.examples) (emit := ExampleGoals.transcript p)
    (good := fun gs => ∀ ρ r, r ∈ gs → r.2.holds p ρ)
    (fun _ h => exampleRow decl.2.2 h)
  exact ⟨⟨fs,specs,lemmas,ex⟩,rows,qs,laws,cases⟩

theorem Ordered.generated (ok : Ordered p t) : generate p = some t := by
  simp [generate,ok.body.generated,ok.spec.generated,ok.lemmaRows.generated,ok.ex.generated]

theorem Ordered.atBody (ok : Ordered p t) (slot : p.fns[i]? = some f)
    (body : f.body.isSome = true) :
    ∃ gs, (i,gs) ∈ t.functions ∧ EchoProgram.picked p f = some gs ∧ Wrapper.AllGoals p gs := by
  have inside : (f,i) ∈ bodies p :=
    List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr slot,body⟩
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp inside
  obtain ⟨pair,found,result⟩ := ok.body.indexed j _ hit
  simp only [issued,Option.map_eq_some_iff] at result
  obtain ⟨gs,gen,rfl⟩ := result
  have mem := List.mem_iff_getElem?.mpr ⟨j,found⟩
  exact ⟨gs,mem,gen,ok.body.valid _ mem⟩

#print axioms series
#print axioms exampleRow
#print axioms build
#print axioms Ordered.generated
#print axioms Ordered.atBody
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
