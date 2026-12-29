import HostMixedRegularRoutes

/-! A package theorem conditional on the static checks, a real model
    and the ordered questions. For the regular fragment body validity
    comes solely from that table. The service branch additionally
    requires the existing all-environment host execution proof. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

def Plans (p : Schema.Program) : Prop :=
  ∀ e ∈ p.examples, ∃ q, ExampleGoals.plan p e = some q

structure Basis (p : Schema.Program) : Prop where
  model : ∃ m, Raw.Full.Goal.Follows p m
  plans : Plans p
  decl : HostReserve.Bridge.declarations p = true
  method : Ready p ∨ ∀ m, Raw.Full.Goal.Follows p m →
    ∀ next, @HostReserve.VC.Package.AllGoals m p next

def Valid (p : Schema.Program) (t : Packet) : Prop :=
  ∀ m, Raw.Full.Goal.Follows p m → @Ordered m p t

variable {p : Schema.Program} {t : Packet} {bs : List UInt8}

theorem declarations [Meaning] (plans : Plans p) (ok : Ordered p t) :
    HostReserve.VC.Package.Declarations p := by
  obtain ⟨spec,lemmas,examples⟩ := ok.declarations
  refine ⟨spec,lemmas,?_⟩
  intro e mem
  obtain ⟨q,hit⟩ := plans e mem
  obtain ⟨ds,r,same,good⟩ := examples e mem
  simp only [ExampleGoals.prepare,hit,Option.some.injEq,Prod.mk.injEq] at same
  cases same.2
  exact ⟨q,hit,fun ρ => (good ρ).2⟩

theorem certified (read : Raw.decodeAll bs = some p) (base : Basis p) (ok : Valid p t) :
    HostReserve.VC.Package.Certified bs p := by
  refine ⟨Raw.uniqueAt read,base.model,fun m eqs => ?_⟩
  letI : Meaning := m
  have ordered := ok m eqs
  refine ⟨declarations base.plans ordered,fun next => ?_⟩
  have checked : @HostReserve.VC.Package.AllGoals m p next := by
    rcases base.method with plain|service
    · exact reserve plain base.decl ordered next
    · exact service m eqs next
  exact ⟨checked,HostReserve.VC.Package.equivalent.mp checked⟩

theorem complete (read : Raw.decodeAll bs = some p) (base : Basis p) (ok : Valid p t)
    (drivers : Drivers) : Coverage.Obligations p drivers ∧ Coverage.Certified bs p drivers ∧
      Transcript.Obligations p drivers ∧ Transcript.Certified bs p drivers := by
  obtain ⟨obligations,result⟩ := Coverage.preservePackage read (certified read base ok) drivers
  exact ⟨obligations,result,Transcript.preserve obligations,Transcript.preserveResult result⟩

#print axioms declarations
#print axioms certified
#print axioms complete
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged
