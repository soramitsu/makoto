import HostTypedMixedPaired
import HostTypedMixedRestriction

/-! Apply the driver replacement criterion to the original Windows Core.
    Discover the service through the generated row list and exclude every
    other function from the suffix check. -/
namespace Makoto.S1.Cooperative.Network.Typed.Mixed
open Schema Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels

set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {obs : Machine.Obs}
    {a : HostBox.Request obs} {f : Func} {q : Node obs} {ids : List Nat} {R : Property}

theorem Outside.member [m : Meaning] (outside : Outside R bs p ids)
    (law : Goal.Follows p m) (event : Switch bs p a f q) : a.fid ∈ ids := by
  apply Classical.byContradiction
  intro away
  obtain ⟨code,body⟩ := event.body
  have only := (outside.2.2 m law a.next a.fid away f code event.index body a.args
    event.typed event.requires a.input).1 a.budget obs a.world a.fuel a.oracle a.tape
  change Completed R bs p a f ∨ Refused bs p a at only
  rcases only with ⟨_,bad,_⟩|⟨_,_,bad,_⟩ <;> rw [event.reached] at bad <;> contradiction

/-- A negative control with the actual dispatcher. A driver that faults on
    demand cannot certify a package that reaches even one handoff. -/
theorem Switch.refuses [m : Meaning] (law : Goal.Follows p m) (event : Switch bs p a f q) :
    ¬ Certified R bs p (fun seen _ => refusal seen) := by
  intro ok
  obtain ⟨code,body⟩ := event.body
  have result := ok.request (a := a) law event.index body event.typed event.requires
  rcases result with ⟨_,bad,_⟩|handoff|⟨_,_,_,bad,_⟩
  · rw [event.reached] at bad
    contradiction
  · exact noTransfer handoff
  · rw [event.reached] at bad
    contradiction

#print axioms Outside.member
#print axioms Switch.refuses
end Makoto.S1.Cooperative.Network.Typed.Mixed

namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
namespace Passage.Frontier.ListenerSteps.Balance
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {left right : Ofuda.Header}
    {R : Typed.Mixed.Property}

theorem handoffEntry (ok : inspect bs depth budget slice = some (p,t,ids))
    (outside : Typed.Mixed.Outside R bs p ids)
    {obs : Machine.Obs} {a : HostBox.Request obs} {f : Func} {q : Node obs}
    [m : Meaning] (law : Goal.Follows p m) (event : Typed.Mixed.Switch bs p a f q) :
    p.entry = some a.fid ∧ a.fid = 10 ∧ f.ensures = [] ∧ f.mayDiverge = true := by
  obtain ⟨entry,index,_,_,empty,_,may⟩ :=
    mixedIndex ok event.index (outside.member law event)
  exact ⟨entry,index,empty,may⟩

theorem replaceIff (runs : Typed.Mixed.Realizes R)
    (ok : inspect bs depth budget slice = some (p,t,ids)) (goals : Generated.AllGoals p t)
    (drivers : Coverage.Drivers) :
    Typed.Mixed.Certified R bs p drivers ↔ Typed.Mixed.Live bs p drivers := by
  obtain ⟨outside,_,referenceOK⟩ := mixedSource runs ok goals
  have dec := (Generated.Automatic.accepted.mp (inspected.mp ok).1).1
  have scope : Typed.Mixed.Services bs p := by
    intro m law obs a f q event
    letI : Meaning := m
    exact (handoffEntry ok outside law event).2.2.2
  have empty : Typed.Mixed.Unconstrained bs p := by
    intro m law obs a f q event
    letI : Meaning := m
    exact (handoffEntry ok outside law event).2.2.1
  have source := (referenceOK (fun _ _ => true) 0).1
  exact (Typed.Mixed.replacement runs dec scope source).trans (Typed.Mixed.progressIff empty)

theorem scheduledIff
    (ok : scheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,left,right,fid))
    (drivers : Coverage.Drivers) :
    Typed.Mixed.Certified (@Typed.MixedReplay) bs p drivers ↔
      Typed.Mixed.Live bs p drivers := by
  obtain ⟨read,goals⟩ := fromPair (readScheduled ok).1
  exact replaceIff Typed.realizes read goals drivers

/-- Use a reference driver only to prove local obligations at its reachable
    pools. The replacement itself receives the full package conclusion. -/
theorem scheduledRestriction
    (ok : scheduled bs xf xs yf ys depth budget slice n = some (p,t,ids,left,right,fid))
    {policy : Profiles.Policy} {floor : Nat} {drivers : Coverage.Drivers}
    (localSteps : Typed.Mixed.Restricts bs p
      (relative (Observation.family (reference p policy floor slice Raw.EchoBudget.worker)))
      drivers) :
    Typed.Mixed.Certified (@Typed.MixedReplay) bs p drivers := by
  obtain ⟨_,_,_,_,all⟩ := mixedScheduled Typed.realizes ok
  have live := (scheduledIff ok _).mp (all policy floor)
  exact (scheduledIff ok drivers).mpr (live.restrict localSteps)

#print axioms handoffEntry
#print axioms replaceIff
#print axioms scheduledIff
#print axioms scheduledRestriction
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
