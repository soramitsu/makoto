import HostTypedSearchSource
import HostTypedGuardedPacket
import HostTypedWeightedGains

/-! At a zero pivot budget the generator can still replay a full
    guarded example using only the original arithmetic implications.
    All summary coefficients and both witnesses are inferred. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Groups.Discovery
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ranked.LexRank Ranked.LexRank.Symbolic
set_option autoImplicit false
set_option maxHeartbeats 44000000
set_option maxRecDepth 65536
open Guarded Guarded.Weighted

def zeroPair : Witnesses := [[0,0],[0,0]]

theorem pairSamples : Search.table Transfer.original 16 0 Transfer.original.specFns =
    some Addition.hints := by cbv

theorem pairDerivations : Transfer.original.specFns.map
    (Search.body Transfer.original Addition.hints 16 0) =
      List.replicate Transfer.original.specFns.length {} := by cbv

theorem pairTranscript : (published (Transfer.packet 1)).map
    (Search.claim Transfer.original Addition.hints 16 0) =
      List.replicate (published (Transfer.packet 1)).length [] := by cbv

theorem pairOrigin : Guarded.review Transfer.original Addition.hints zeroPair 16 = true := by cbv

theorem pairSynthesized : search Transfer.core 16 0 =
    some ⟨Addition.ranks,Addition.hints,zeroPair,
      Combinations.trivialCertificate Transfer.original (Transfer.packet 1)⟩ := by
  apply searched.mpr
  refine ⟨Transfer.original,Transfer.packet 1,Addition.hints,
    Raw.decodeAll_iff.mpr ⟨256,Transfer.decoded⟩,Transfer.generated,pairSamples,?_⟩
  rw [assemble,pairDerivations,pairTranscript]
  rfl

theorem pairDiscovered : verify Transfer.core 64 16 0 =
    some (Transfer.original,Transfer.packet 1) := by
  obtain ⟨checked,reg,_,claims⟩ := Preconditions.verified.mp Transfer.checked
  exact Discovery.checked.mpr ⟨_,pairSynthesized,
    Combinations.preserves (Preconditions.verified.mpr ⟨checked,reg,pairOrigin,claims⟩)⟩

#print axioms pairSamples
#print axioms pairDerivations
#print axioms pairTranscript
#print axioms pairOrigin
#print axioms pairSynthesized
#print axioms pairDiscovered
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Groups.Discovery
