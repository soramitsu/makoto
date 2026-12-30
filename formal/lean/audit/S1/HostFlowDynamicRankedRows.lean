import HostFlowDynamicSelected
import HostFlowDynamicOfudaSource

/-! Keep semantic task duties under phase synthesis and direct Ofuda
    replay. The caller supplies behavior only for the recovered indices.
    This includes the totality threshold of each nonpartial entry. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {plan : Plan} {ids : List Nat} {drivers : Drivers}
    {bs observer base : List UInt8} {d : Document} {t : Packet} {ls : List Ukehi.Line}
    {profile : String} {rows : List (List UInt8)} {next : Nat}

namespace Generated
variable {u : Ranked.Phase.Schedule} {v : Ranked.Plan} {depth budget : Nat}

namespace Recursive

theorem selected (ok : check bs u depth = some (p,t,ids)) (goals : AllGoals p t) :
    Selected bs p ids drivers ↔ Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨dec,_,_,left⟩ := accepted.mp ok
  obtain ⟨_,_,hasModel,equiv,_⟩ := source ok
  exact semanticRows dec left hasModel (equiv.mp goals)

namespace Search

theorem selected (ok : check bs v depth = some (p,t,ids)) (goals : AllGoals p t) :
    Selected bs p ids drivers ↔ Coverage.Transcript.Certified bs p drivers :=
  Recursive.selected (equivalent.mp ok) goals

#print axioms selected
end Search

#print axioms selected
end Recursive

namespace Automatic

theorem selected (ok : check bs depth budget = some (p,t,ids)) (goals : AllGoals p t) :
    Selected bs p ids drivers ↔ Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨dec,_,_,left⟩ := accepted.mp ok
  obtain ⟨_,_,hasModel,equiv,_⟩ := source ok
  exact semanticRows dec left hasModel (equiv.mp goals)

theorem replaySelected (ok : replay bs profile base rows depth budget = some (p,t,ids)) :
    Selected bs p ids drivers ↔ Coverage.Transcript.Certified bs p drivers :=
  selected (rechecked.mp ok).1 (independent ok).2.2.2.1

#print axioms selected
#print axioms replaySelected
end Automatic

namespace Ofuda
open NativeProof EvidenceReplay CoreJson
variable {h : Header} {file : Bytes}

theorem selected (ok : verify bs file rows depth budget = some (p,t,ids,h,ls)) :
    Selected bs p ids drivers ↔ Coverage.Transcript.Certified bs p drivers :=
  Automatic.replaySelected (verified.mp ok).2.2.2

#print axioms selected
end Ofuda
end Generated
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
