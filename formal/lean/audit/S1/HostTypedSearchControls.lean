import HostTypedSearchTransport
import HostTypedSearchWeighted
import HostTypedSearchGuarded
import HostTypedWeightedNegative
import HostTypedGuardedNegative

/-! Both generated certificates survive independent byte replay.
    An insufficient multiplier bound leaves the real joint implication
    open. A false implication cannot pass even with arbitrary bytes
    or an alternative (untrusted) search algorithm. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Groups.Discovery
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ranked.LexRank Ranked.LexRank.Symbolic
set_option autoImplicit false
set_option maxHeartbeats 44000000
set_option maxRecDepth 65536
open Guarded Guarded.Weighted

theorem weightedRun :
    (Wire.produce Sample.core 16 4).bind (Wire.check Sample.core 64 16) =
      some (Sample.original,Sample.packet 0) := by
  rw [Wire.restored,discovered]

theorem guardedRun :
    (Wire.produce Transfer.core 16 0).bind (Wire.check Transfer.core 64 16) =
      some (Transfer.original,Transfer.packet 1) := by
  rw [Wire.restored,pairDiscovered]

theorem missed :
    Weighted.review Sample.original Sample.hints zeroTriple
      (Sample.original.specFns.map (Search.body Sample.original Sample.hints 16 3)) 16 =
        false := by cbv

theorem exhausted : (Wire.produce Sample.core 16 3).isSome = true ∧
    (Wire.produce Sample.core 16 3).bind (Wire.check Sample.core 64 16) = none := by
  let z := assemble Sample.original (Sample.packet 0) 16 3 Sample.hints
  have hit : search Sample.core 16 3 = some z :=
    searched.mpr ⟨Sample.original,Sample.packet 0,Sample.hints,
      Raw.decodeAll_iff.mpr ⟨256,Sample.decoded⟩,Sample.generated,samples,rfl⟩
  refine ⟨by rw [Wire.produce,hit]; rfl,?_⟩
  rw [Wire.restored]
  cases result : verify Sample.core 64 16 3 with
  | none => rfl
  | some pair =>
    obtain ⟨p,t⟩ := pair
    obtain ⟨offer,found,pass⟩ := Discovery.checked.mp result
    rw [hit] at found
    obtain rfl := Option.some.inj found
    obtain ⟨read,_,good,_⟩ := Combinations.verified.mp pass
    have actual := (Generated.Groups.accepted.mp (inspected.mp read).1).1
    rw [Raw.decodeAll_iff.mpr ⟨256,Sample.decoded⟩] at actual
    obtain rfl := Option.some.inj actual
    exact False.elim (Bool.false_ne_true (missed.symm.trans good))

theorem refuse {bs : List UInt8} {p : Schema.Program} {t : Packet}
    (read : decodeAll bs = some p) (gen : generate p = some t) (bad : ¬ AllGoals p t)
    (bytes : List UInt8) (b d : Nat) : Wire.check bs b d bytes = none := by
  cases hit : Wire.check bs b d bytes with
  | none => rfl
  | some pair =>
    obtain ⟨q,u⟩ := pair
    obtain ⟨_,_,pass⟩ := Wire.accepted.mp hit
    have source := (Combinations.verified.mp pass).1
    have original := Generated.Groups.accepted.mp (inspected.mp source).1
    rw [read] at original
    obtain ⟨same,_,made,_⟩ := original
    obtain rfl := Option.some.inj same
    rw [gen] at made
    obtain rfl := Option.some.inj made
    exact False.elim (bad (Combinations.discharged pass))

theorem badGuard {bs : List UInt8} (read : decodeAll bs = some (Sample.program "2"))
    (bytes : List UInt8) (b d : Nat) : Wire.check bs b d bytes = none :=
  refuse read Sample.generatedChange Sample.falseGoal.2 bytes b d

theorem badCall {bs : List UInt8} (read : decodeAll bs = some (Transfer.source "2"))
    (bytes : List UInt8) (b d : Nat) : Wire.check bs b d bytes = none :=
  refuse read Transfer.generatedChange Transfer.falseGoal.2 bytes b d

#print axioms weightedRun
#print axioms guardedRun
#print axioms missed
#print axioms exhausted
#print axioms refuse
#print axioms badGuard
#print axioms badCall
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Generated.Groups.Discovery
