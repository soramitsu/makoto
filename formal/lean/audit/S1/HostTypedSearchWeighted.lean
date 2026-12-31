import HostTypedSearchSource
import HostTypedWeightedEntry

/-! Search infers the rank scheme, witnesses, affine coefficients
    and each integer cut for the complete weighted stream. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Groups.Discovery
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ranked.LexRank Ranked.LexRank.Symbolic
set_option autoImplicit false
set_option maxHeartbeats 44000000
set_option maxRecDepth 65536
open Guarded Guarded.Weighted

def zeroTriple : Witnesses := [[0,0,0],[0,0,0]]

theorem samples : Search.table Sample.original 16 0 Sample.original.specFns =
    some Sample.hints := by cbv

theorem derivations :
    Sample.original.specFns.map (Search.body Sample.original Sample.hints 16 4) =
      Sample.bodies := by cbv

theorem transcript : (published (Sample.packet 0)).map (Search.claim Sample.original Sample.hints 16 4) =
    Sample.claims := by cbv

theorem withOrigin : Weighted.review Sample.original Sample.hints zeroTriple Sample.bodies 16 = true := by
  cbv

theorem synthesized : search Sample.core 16 4 =
    some ⟨Addition.ranks,Sample.hints,zeroTriple,Sample.evidence⟩ := by
  apply searched.mpr
  refine ⟨Sample.original,Sample.packet 0,Sample.hints,
    Raw.decodeAll_iff.mpr ⟨256,Sample.decoded⟩,Sample.generated,samples,?_⟩
  rw [assemble,derivations,transcript]
  rfl

theorem discovered : verify Sample.core 64 16 4 = some (Sample.original,Sample.packet 0) := by
  exact checked.mpr ⟨_,synthesized,Combinations.verified.mpr
    ⟨(Combinations.verified.mp Sample.checked).1,Sample.regular,withOrigin,Sample.accepted⟩⟩

#print axioms samples
#print axioms derivations
#print axioms transcript
#print axioms withOrigin
#print axioms synthesized
#print axioms discovered
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Groups.Discovery
