import HostTypedMixedReplacement
import HostTypedExecutableSource
import HostMixedShutdownWorkerRoundMaximal

/-! Connect replacement on the original bytes to terminal selection.
    The equivalence is independent of a policy or budget formula. Apply it
    also to the typed main entry read back from a pair of releases. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
namespace Passage.Frontier.ListenerSteps.Balance
open Mutex.Accept Duration.SharedEntry
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf prelude : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat}
    {left right : Ofuda.Header} {x y : Ofuda.Files.Ledger}
    {R : Typed.Mixed.Property} {drivers : Coverage.Drivers}

theorem maximalIff (runs : Typed.Mixed.Realizes R)
    (read : inspect bs depth budget slice = some (p,t,ids)) (goals : Generated.AllGoals p t) :
    Typed.Mixed.Certified R bs p drivers ↔ (ids = [10] → Maximal bs p drivers) := by
  obtain ⟨outside,shape,_⟩ := mixedSource runs read goals
  constructor
  · intro cert h
    subst ids
    obtain ⟨hit,allowed,_⟩ := inspected.mp read
    have dec := (Generated.Automatic.accepted.mp hit).1
    simp only [passes,List.isEmpty_cons,Bool.false_or,
      Bool.and_eq_true,Option.isSome_iff_exists] at allowed
    obtain ⟨_,other,run⟩ := allowed
    have src := (sameCore run).1
    have same := (Coverage.Transcript.checked src).1
    cases Option.some.inj (dec.symm.trans same)
    exact maximal.mpr (Schedule.sessions src cert.1)
  · intro traces
    apply (replaceIff runs read goals drivers).mpr
    intro m law obs a f q event
    letI : Meaning := m
    have mem := outside.member law event
    obtain ⟨_,id,params,_,_,_,_⟩ := mixedIndex read event.index mem
    have args : a.args = [] := List.length_eq_zero_iff.mp
      (by rw [event.typed.count,params]; rfl)
    have h : ids = [10] := shape.resolve_left (fun no => by rw [no] at mem; contradiction)
    exact Schedule.exactReplay.mpr ((maximal.mp (traces h))
      (Typed.Mixed.inputOf a) id args obs a.oracle a.tape q event.reached)

/-- Local simulation suffices even for full terminal selection. The new
    driver need not be a member of the reference policy family. -/
theorem restrictedMaximal
    (ok : scheduled bs xf xs yf ys depth budget slice n = some (p,t,[10],left,right,fid))
    {policy : Profiles.Policy} {floor : Nat}
    (localSteps : Typed.Mixed.Restricts bs p
      (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker)))
      drivers) :
    Maximal bs p drivers := by
  obtain ⟨read,goals⟩ := fromPair (readScheduled ok).1
  exact (maximalIff Typed.realizes read goals).mp (scheduledRestriction ok localSteps) rfl

theorem executableMaximal (read : executable bs depth budget n = some (p,t,ids,fid))
    (goals : Generated.AllGoals p t) (traces : ids = [10] → Maximal bs p drivers) :
    Typed.Clock.Package.Main bs p ids drivers fid := by
  obtain ⟨checked,entry,valid,_⟩ := executableIff.mp read
  have outside := (mixedSource Typed.Clock.realizes checked goals).1
  have partials : Typed.Clock.Package.Partial p ids :=
    fun _ _ idx inside => (mixedIndex checked idx inside).2.2.2.2.2.2
  have cert := (maximalIff Typed.Clock.realizes checked goals).mpr traces
  exact Typed.Clock.Package.main (Typed.Clock.Package.table outside partials cert)
    (entryChecked checked entry).1 valid

/-- Each request can use its own certified worker allowance. Ordinary
    programs require no scheduler premise. -/
theorem releaseMaximal
    (ok : release bs xf xs yf ys prelude depth budget slice n = some (p,t,ids,x,y,fid))
    (served : ids = [10] → Serves p drivers) :
    Typed.Clock.Package.Main bs p ids drivers fid ∧ (ids = [10] → Maximal bs p drivers) := by
  obtain ⟨read,goals⟩ := releaseExecutable ok
  have sessions := (byRequest (executableIff.mp read).1 goals served).2
  have traces : ids = [10] → Maximal bs p drivers := fun h => maximal.mpr (sessions h)
  exact ⟨executableMaximal read goals traces,traces⟩

#print axioms maximalIff
#print axioms restrictedMaximal
#print axioms executableMaximal
#print axioms releaseMaximal
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
