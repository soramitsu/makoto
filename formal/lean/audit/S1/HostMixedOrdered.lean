import HostMixedTerms

/-! Extract a complete ordered question table from the same decoded
    release as the source contracts. An exact question match leaves
    Echo's all-budget scheduler obligation unchanged. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {t : Packet} {kind : Service}

theorem Ordered.declarations [Meaning] (h : Ordered p t) :
    HostReserve.VC.Package.TranscriptDeclarations p := by
  refine ⟨?_,?_,?_⟩
  · intro i inside
    obtain ⟨qs,hit,read⟩ := h.spec.indexed i i (by simp [inside])
    exact ⟨qs,read,h.spec.valid qs (List.mem_iff_getElem?.mpr ⟨i,hit⟩)⟩
  · intro i inside
    obtain ⟨qs,hit,read⟩ := h.lemmaRows.indexed i i (by simp [inside])
    exact ⟨qs,read,h.lemmaRows.valid qs (List.mem_iff_getElem?.mpr ⟨i,hit⟩)⟩
  · intro e inside
    obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp inside
    obtain ⟨gs,hit,read⟩ := h.ex.indexed i _ slot
    have valid := h.ex.valid gs (List.mem_iff_getElem?.mpr ⟨i,hit⟩)
    obtain ⟨ds,q,first,_⟩ := ExampleGoals.transcriptMeaning (ρ := fun _ => .unit) read
    refine ⟨ds,q,first,?_⟩
    intro ρ
    obtain ⟨_,_,same,truth⟩ := ExampleGoals.transcriptMeaning (ρ := ρ) read
    cases Option.some.inj (first.symm.trans same)
    exact truth.mp (valid ρ)

theorem equivalent [Meaning] :
    (∃ table, Ordered p table) ↔
      Functions p ∧ HostReserve.VC.Package.TranscriptDeclarations p := by
  constructor
  · rintro ⟨_,h⟩
    refine ⟨?_,h.declarations⟩
    intro i f slot body
    obtain ⟨gs,_,gen,good⟩ := h.atBody slot body
    exact ⟨gs,gen,good⟩
  exact fun pair => build pair.1 pair.2

structure Evidence (bs : List UInt8) (kind : Service) (p : Schema.Program) (t : Packet) : Prop where
  decoded : ∀ q, Raw.Represents bs q ↔ q = p
  generated : generate p = some t
  model : ∃ m, Raw.Full.Goal.Follows p m
  valid : ∀ m, Raw.Full.Goal.Follows p m → @Ordered m p t
  remaining : ∀ drivers m, Obligations p drivers ↔ @Remaining m p drivers kind.route

theorem proved (ok : release bs kind.route = some p) : ∃ result, Evidence bs kind p result := by
  obtain ⟨read,model,decl,rest⟩ := inspect ok
  have all (m : Meaning) (eqs : Raw.Full.Goal.Follows p m) :
      ∃ packet, @Ordered m p packet :=
    @build m p (functions (kind := kind) ok eqs) (decl m eqs)
  obtain ⟨m,eqs⟩ := model
  obtain ⟨packet,valid⟩ := all m eqs
  have original := valid.generated
  refine ⟨packet,Raw.uniqueAt read,original,⟨m,eqs⟩,?_,rest⟩
  intro other follows
  obtain ⟨_,table⟩ := all other follows
  cases Option.some.inj (original.symm.trans table.generated)
  exact table

private def rowEquality (a b : Obligation) : Decidable (a = b) := by
  cases a
  cases b
  rw [Obligation.mk.injEq]
  infer_instance

local instance : DecidableEq Obligation := rowEquality

local instance : DecidableEq SpecQuestions.Question := by
  intro a b
  cases a
  cases b
  rw [SpecQuestions.Question.mk.injEq]
  infer_instance

def same (a b : Packet) : Bool :=
  decide (a.functions = b.functions ∧ a.specs = b.specs ∧ a.lemmas = b.lemmas ∧
    a.examples = b.examples)

theorem exact {a b : Packet} : same a b = true ↔ a = b := by
  cases a
  cases b
  simp only [same,decide_eq_true_eq,Packet.mk.injEq]

def read (bs : List UInt8) (kind : Service) : Option (Schema.Program × Packet) := do
  let p ← release bs kind.route
  let table ← generate p
  return (p,table)

def check (bs : List UInt8) (kind : Service) (t : Packet) : Option Schema.Program := do
  let (p,table) ← read bs kind
  guard (same table t)
  return p

theorem readIff : read bs kind = some (p,t) ↔
    release bs kind.route = some p ∧ Evidence bs kind p t := by
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,ok,_,made,rfl,rfl⟩
    obtain ⟨_,h⟩ := proved (kind := kind) ok
    cases Option.some.inj (made.symm.trans h.generated)
    exact ⟨ok,h⟩
  · rintro ⟨ok,h⟩
    exact ⟨p,ok,t,h.generated,rfl,rfl⟩

theorem accepted : check bs kind t = some p ↔
    release bs kind.route = some p ∧ Evidence bs kind p t := by
  rw [← readIff]
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.exists,exact]
  constructor
  · rintro ⟨_,_,ok,_,rfl,rfl⟩
    exact ok
  · exact fun h => ⟨p,t,h,(),rfl,rfl⟩

theorem source {m : Meaning} {drivers : Drivers} (ok : check bs kind t = some p)
    (safety : @Remaining m p drivers kind.route) : Certified bs p drivers :=
  obtainResult (accepted.mp ok).1 safety

#print axioms Ordered.declarations
#print axioms equivalent
#print axioms proved
#print axioms exact
#print axioms readIff
#print axioms accepted
#print axioms source
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
