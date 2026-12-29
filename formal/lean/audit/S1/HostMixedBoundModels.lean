import HostMixedBoundBytes

/-! The same model validates the identified claims, local call laws,
    decoded declarations and executions. Existence follows from the
    release, independently of the witness to any given obligation.
    On a service the host execution proof still comes from Basis. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

structure Interprets (m : Meaning) (bs : List UInt8) (p : Schema.Program) (t : Packet)
    (seen : Ukehi.Inventory) (ls : List Line) : Prop where
  follows : Raw.Full.Goal.Follows p m
  questions : @Ordered m p t
  answers : @Answers m p seen ls
  laws : ∀ g ∈ extra t, @Obligation.Valid m p g
  declarations : @HostReserve.VC.Package.Declarations m p
  calls : ∀ next, @HostReserve.VC.Package.Correct m p next
  execution : ∀ drivers next, @Coverage.Correct m bs p next drivers

structure Result (bs : List UInt8) (profile : Profile) (p : Schema.Program) (t : Packet)
    (seen : Ukehi.Inventory) (ls : List Line) : Prop where
  decoded : Raw.decodeAll bs = some p
  canonical : ∀ q, Raw.Represents bs q ↔ q = p
  bound : Aligned p t profile seen ls
  model : ∃ m, Interprets m bs p t seen ls
  every : ∀ m, Raw.Full.Goal.Follows p m → Interprets m bs p t seen ls

variable {p : Schema.Program} {t : Packet} {seen : Ukehi.Inventory} {ls : List Line}
    {profile : Profile} {bs : List UInt8} {r : WindowsContracts.Route}

theorem interpreted (dec : Raw.decodeAll bs = some p)
    (h : Aligned p t profile seen ls) (base : Basis p) (valid : Valid p t) :
    Result bs profile p t seen ls := by
  have core := certified dec base valid
  have each (m : Meaning) (eqs : Raw.Full.Goal.Follows p m) :
      Interprets m bs p t seen ls := by
    letI : Meaning := m
    have ok := valid m eqs
    obtain ⟨truth,laws⟩ := h.ordered.mp ok
    obtain ⟨decl,proved⟩ := core.2.2 m eqs
    refine ⟨eqs,ok,truth,laws,decl,fun n => (proved n).2,?_⟩
    intro drivers next
    exact Coverage.table dec (Coverage.liftTable (proved next).1)
  obtain ⟨m,eqs⟩ := base.model
  exact ⟨dec,core.1,h,⟨m,each m eqs⟩,each⟩

theorem sufficient (hit : observe bs profile seen = some (p,t,ls))
    (base : Basis p)
    (answers : ∀ m, Raw.Full.Goal.Follows p m → @Answers m p seen ls)
    (laws : ∀ m, Raw.Full.Goal.Follows p m → ∀ g ∈ extra t, @Obligation.Valid m p g) :
    Result bs profile p t seen ls := by
  obtain ⟨dec,gen,matched⟩ := observed.mp hit
  have bound := aligned gen matched
  refine interpreted dec bound base ?_
  intro m eqs
  exact bound.ordered.mpr ⟨answers m eqs,laws m eqs⟩

theorem verified (ok : verify bs r seen = some (p,t,ls)) :
    Result bs (choose r) p t seen ls := by
  obtain ⟨selected,release,hit⟩ := accepted.mp ok
  obtain ⟨dec,gen,matched⟩ := observed.mp hit
  obtain ⟨_,same,valid⟩ := Discharged.inventory release selected
  cases Option.some.inj (same.symm.trans gen)
  exact interpreted dec (aligned gen matched) (basis release) valid

theorem perKey (ok : verify bs r seen = some (p,t,ls))
    {i : Nat} {k : Ukehi.Label} (pos : seen.goals[i]? = some k) :
    ∃ g, (published t)[i]? = some g ∧ ls[i]? = some (k,g) ∧
      lookup ls k.id = [(k,g)] ∧ ∃ m, @Claim.valid m p g ∧ Interprets m bs p t seen ls ∧
        ∀ other, Raw.Full.Goal.Follows p other → @Claim.valid other p g := by
  have witness := verified ok
  obtain ⟨g,atClaim,atLine,unique⟩ := witness.bound.byIndex pos
  have mem := List.mem_iff_getElem?.mpr ⟨i,atClaim⟩
  obtain ⟨m,truth⟩ := witness.model
  refine ⟨g,atClaim,atLine,unique,m,publicValid truth.questions mem,truth,?_⟩
  intro other eqs
  exact publicValid (witness.every other eqs).questions mem

#print axioms interpreted
#print axioms sufficient
#print axioms verified
#print axioms perKey
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding
