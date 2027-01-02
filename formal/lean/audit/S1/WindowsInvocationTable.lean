import WindowsSchedulePacket

/-! Generate the ordinary companion of a separately checked task entry.
    Retain the original function indices and every declaration and example.
    The unhandled task must be exactly the entry in the ordinary plan. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Invocation
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Erased.Interleaved.Table.Compound.Recursive
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

def others (p : Schema.Program) (entry : Nat) := (bodies p).filter fun a => a.2 != entry

def ordinary (p : Schema.Program) (entry : Nat) : Option Packet := do
  let fs ← (others p entry).mapM (ServiceRows.issued p)
  let ss ← (List.range p.specFns.length).mapM (SpecQuestions.goals p)
  let ls ← (List.range p.lemmas.length).mapM (LemmaQuestions.goals p)
  let es ← p.examples.mapM (ExampleGoals.transcript p)
  return ⟨fs,ss,ls,es⟩

/-- Try expansion from the decoded equations and checked example membership
    only when the original equation and arithmetic solvers leave a row open. -/
def companionMethod : Carriers.Live.Method where
  solve p c := (Arithmetic.method 6 3).solve p c || match c with
    | .obligation g => Receipts.Expansion.expanded p g
    | .example t => Receipts.Grounded.examples p && Receipts.Grounded.issued p t
  sound law ok := by
    rcases Bool.or_eq_true_iff.mp ok with hit | more
    · exact (Arithmetic.method 6 3).sound law hit
    rename_i p m c
    cases c with
    | obligation g => exact Receipts.Expansion.expandedValid law more
    | «example» t =>
      obtain ⟨checked,found⟩ := Bool.and_eq_true_iff.mp more
      exact Receipts.Grounded.issuedAt (Receipts.Grounded.produced law checked) found

def verifyTable (bs : List UInt8) : Option (Schema.Program × Nat × Packet) := do
  let p ← Raw.decodeAll bs
  let entry ← p.entry
  let f ← p.fns[entry]?
  guard (f.body.isSome && decide (Generated.remaining p = some [entry]))
  let t ← ordinary p entry
  guard (Receipts.Table.localChecks p t && Carriers.audit p 64 t &&
    (Carriers.Live.work companionMethod p t).isEmpty)
  return (p,entry,t)

structure Exact (p : Schema.Program) (entry : Nat) (t : Packet) : Prop where
  task : ∃ f, p.fns[entry]? = some f ∧ f.body.isSome = true
  generated : ordinary p entry = some t
  functions : (others p entry).mapM (ServiceRows.issued p) = some t.functions
  count : t.functions.length = (others p entry).length
  position : ∀ (k i : Nat) (f : Func), (others p entry)[k]? = some (f,i) →
    ∃ gs, t.functions[k]? = some (i,gs) ∧ HostLive.StaticFlow.EchoProgram.picked p f = some gs
  other : ∀ (i : Nat) (f : Func), i ≠ entry → p.fns[i]? = some f → f.body.isSome = true →
    ∃ gs, (i,gs) ∈ t.functions ∧ HostLive.StaticFlow.EchoProgram.picked p f = some gs
  specs : (List.range p.specFns.length).mapM (SpecQuestions.goals p) = some t.specs
  lemmas : (List.range p.lemmas.length).mapM (LemmaQuestions.goals p) = some t.lemmas
  examples : p.examples.mapM (ExampleGoals.transcript p) = some t.examples
  supplied : ∀ c ∈ Carriers.rows t, Carriers.Supplied p (Carriers.variables c)

variable {p : Schema.Program} {entry : Nat} {t : Packet} {bs : List UInt8}

theorem exactTable {f : Func} (hit : p.fns[entry]? = some f) (task : f.body.isSome = true)
    (ok : ordinary p entry = some t) (audit : Carriers.audit p 64 t = true) : Exact p entry t := by
  have built := ok
  simp only [ordinary,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨fs,fns,ss,specs,ls,lemmas,es,examples,rfl⟩ := ok
  have seq := Discharged.indexed fns
  have locate : ∀ (k i : Nat) (g : Func), (others p entry)[k]? = some (g,i) →
      ∃ gs, fs[k]? = some (i,gs) ∧ HostLive.StaticFlow.EchoProgram.picked p g = some gs := by
    intro k i g atK
    obtain ⟨row,whereAt,made⟩ := seq.indexed k _ atK
    simp only [ServiceRows.issued,Option.map_eq_some_iff] at made
    obtain ⟨gs,goals,rfl⟩ := made
    exact ⟨gs,whereAt,goals⟩
  refine ⟨⟨f,hit,task⟩,built,fns,seq.size,locate,?_,specs,lemmas,examples,
    fun c mem => Carriers.supplies (List.all_eq_true.mp audit c mem)⟩
  intro i g ne atI body
  have mem : (g,i) ∈ others p entry :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr atI,body⟩,
      by simpa using ne⟩
  obtain ⟨k,atK⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨gs,found,goals⟩ := locate k i g atK
  exact ⟨gs,List.mem_iff_getElem?.mpr ⟨k,found⟩,goals⟩

theorem ordinaryChecked (ok : verifyTable bs = some (p,entry,t)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ p.entry = some entry ∧
    Generated.remaining p = some [entry] ∧ (∃ m, Follows p m) ∧
    Generated.AllGoals p t ∧ Carriers.Live.Complete p t ∧ Exact p entry t := by
  simp only [verifyTable,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,decide_eq_true_eq,
    List.isEmpty_iff,Receipts.Table.localChecks] at ok
  obtain ⟨p,read,entry,root,f,hit,_,⟨task,left⟩,t,built,_,⟨⟨⟨model,_⟩,audit⟩,empty⟩,rfl,rfl,rfl⟩ := ok
  have done := Carriers.Live.closed empty
  exact ⟨Raw.uniqueAt read,root,left,Laws.existsMeaning model,Carriers.Live.publicGoals done,
    done,exactTable hit task built audit⟩

#print axioms exactTable
#print axioms ordinaryChecked
end Makoto.S1.Cooperative.Network.Typed.Fork.Invocation
