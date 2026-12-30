import HostMixedPrintedRead
import HostMixedPrintedExamples
import HostMixedPrintedDuties

/-! Every accepted question has its actual observer spelling, a unique
    semantic lookup, and truth under every interpretation of the decoded
    declarations. Echo uses the parent release, which retains the task
    scheduler obligation. The scalar heap route remains ineligible. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

def select : Transcript.Route → Profile
  | .ordinary r => choose r
  | .parent => .two

def allowed : Transcript.Route → Bool
  | .ordinary r => eligible r
  | .parent => true

def verify (bs : List UInt8) (r : Transcript.Route) (seen : Ukehi.Inventory)
    (printed : List String) : Option (Schema.Program × Packet × List Ukehi.Line) := do
  guard (allowed r)
  read (Transcript.release bs r) (select r) seen printed

variable {bs : List UInt8} {r : Transcript.Route} {seen : Ukehi.Inventory}
    {printed : List String} {p : Schema.Program} {t : Packet} {ls : List Ukehi.Line}

theorem verified : verify bs r seen printed = some (p,t,ls) ↔
    allowed r = true ∧ Transcript.release bs r = some p ∧ generate p = some t ∧
      bindLabels p t seen (select r) = some ls ∧ ls.mapM (render p) = some printed := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,readIff]
  constructor
  · exact fun ⟨_,permit,rest⟩ => ⟨permit,rest⟩
  exact fun ⟨permit,rest⟩ => ⟨(),permit,rest⟩

theorem closed {q : WindowsContracts.Route}
    (ok : verify bs (.ordinary q) seen printed = some (p,t,ls)) :
    Binding.Result bs (choose q) p t seen ls := by
  obtain ⟨permit,release,gen,tag,_⟩ := verified.mp ok
  apply Binding.verified (r := q)
  have made : Discharged.read bs q = some (p,t) := Discharged.bytes.mpr ⟨permit,release,gen⟩
  change bindLabels p t seen (choose q) = some ls at tag
  simp [Binding.verify,made,tag]

theorem echo (ok : verify bs .parent seen printed = some (p,t,ls)) :
    (∀ m, Raw.Full.Goal.Follows p m → @HostReserve.VC.Package.Echo.Boundary m p) ∧
    (∀ drivers m, Transcript.Obligations p drivers ↔ @Transcript.Parent m p drivers) ∧
    ∀ drivers, ¬Coverage.Certified bs p drivers := by
  have released := (verified.mp ok).2.1
  have checked := (Transcript.checked released).2.1
  have boundary := (HostReserve.VC.Package.Echo.inspected checked).2.2.2.2
  exact ⟨fun m eqs => (boundary m eqs).2,fun _ _ => Transcript.pending released,
    fun _ => Transcript.notScalar released⟩

structure Evidence (bs : List UInt8) (r : Transcript.Route) (p : Schema.Program)
    (t : Packet) (seen : Ukehi.Inventory) (ls : List Ukehi.Line) (printed : List String) : Prop where
  decoded : Raw.decodeAll bs = some p
  canonical : ∀ q, Raw.Represents bs q ↔ q = p
  identified : Printed p t (select r) seen ls printed
  labels : bindLabels p t seen (select r) = some ls
  model : ∃ m, Raw.Full.Goal.Follows p m
  every : ∀ m, Raw.Full.Goal.Follows p m → @Ordered m p t ∧ @Answers m p seen ls ∧
    (∀ g ∈ extra t, @Obligation.Valid m p g) ∧ @HostReserve.VC.Package.TranscriptDeclarations m p
  remaining : ∀ drivers m, Transcript.Obligations p drivers ↔ @Transcript.Remaining m p drivers r

theorem certify (ok : verify bs r seen printed = some (p,t,ls)) :
    Evidence bs r p t seen ls printed := by
  obtain ⟨_,release,gen,tag,output⟩ := verified.mp ok
  obtain ⟨dec,model,_,remaining⟩ := Transcript.inspect release
  have keys := Binding.aligned gen tag
  refine ⟨dec,Raw.uniqueAt dec,⟨keys,indexed output⟩,tag,model,?_,remaining⟩
  intro m eqs
  letI : Meaning := m
  have rows : Ordered p t := by
    cases r with
    | ordinary q => exact ((closed ok).every m eqs).questions
    | parent =>
      obtain ⟨_,proof⟩ := ServiceRows.proved (kind := .echo) release
      cases Option.some.inj (proof.generated.symm.trans gen)
      exact proof.valid m eqs
  obtain ⟨answers,laws⟩ := keys.ordered.mp rows
  exact ⟨rows,answers,laws,rows.declarations⟩

theorem perKey (ok : verify bs r seen printed = some (p,t,ls))
    {i : Nat} {k : Ukehi.Label} (pos : seen.goals[i]? = some k) :
    ∃ g z, (published t)[i]? = some g ∧ ls[i]? = some (k,g) ∧
      lookup ls k.id = [(k,g)] ∧ printed[i]? = some z ∧ render p (k,g) = some z ∧
      (∃ m, Raw.Full.Goal.Follows p m ∧ @Ukehi.Claim.valid m p g) ∧
      ∀ m, Raw.Full.Goal.Follows p m → @Ukehi.Claim.valid m p g := by
  have witness := certify ok
  obtain ⟨g,z,term,line,only,text,exactText⟩ := witness.identified.atKey pos
  have all (m : Meaning) (eqs : Raw.Full.Goal.Follows p m) : @Ukehi.Claim.valid m p g :=
    publicValid (witness.every m eqs).1 (List.mem_of_getElem? term)
  obtain ⟨m,eqs⟩ := witness.model
  exact ⟨g,z,term,line,only,text,exactText,⟨m,eqs,all m eqs⟩,all⟩

#print axioms verified
#print axioms closed
#print axioms echo
#print axioms certify
#print axioms perKey
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
