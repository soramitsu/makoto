import HostTypedReleaseMain

/-! Isolate the exact slice threshold of the service checker.
    Its other checks, including those of the publication rule, are
    invariant once a slice has room for nineteen steps. -/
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
variable {bs xf yf prelude : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {x y : Ofuda.Files.Ledger}

theorem sameSupport (wide : 19 ≤ slice) :
    supports bs p slice = supports bs p 19 := by
  have room : 14 ≤ slice := by omega
  simp only [supports, Publication.checked, Passage.checked, wide, room,
    decide_true, show decide (19 ≤ 19) = true by decide,
    show decide (14 ≤ 19) = true by decide]

theorem exactService :
    serviceAt bs slice = some p ↔ 19 ≤ slice ∧ serviceAt bs 19 = some p := by
  have same (wide : 19 ≤ slice) : serviceAt bs slice = serviceAt bs 19 := by
    unfold serviceAt
    simp only [sameSupport wide]
  constructor
  · intro run
    have valid := (sameCore run).2.2
    simp only [supports,Bool.and_eq_true,decide_eq_true_eq] at valid
    have wide : 19 ≤ slice := by
      repeat' first | exact valid | replace valid := valid.1
    exact ⟨wide,same wide ▸ run⟩
  rintro ⟨wide,pass⟩
  rwa [same wide]

theorem exactSlice :
    inspect bs depth budget slice = some (p,t,ids) ↔
      inspect bs depth budget 19 = some (p,t,ids) ∧ (ids = [] ∨ 19 ≤ slice) := by
  simp only [inspected,passes,Bool.or_eq_true,List.isEmpty_iff,Bool.and_eq_true,
    decide_eq_true_eq,Option.isSome_iff_exists]
  constructor
  · rintro ⟨ok,none|⟨one,q,service⟩,extra⟩
    · exact ⟨⟨ok,.inl none,extra⟩,.inl none⟩
    obtain ⟨wide,at19⟩ := exactService.mp service
    exact ⟨⟨ok,.inr ⟨one,q,at19⟩,extra⟩,.inr wide⟩
  rintro ⟨⟨ok,choice,extra⟩,size⟩
  refine ⟨ok,?_,extra⟩
  rcases size with none|wide
  · exact .inl none
  rcases choice with none|⟨one,q,at19⟩
  · exact .inl none
  exact .inr ⟨one,q,exactService.mpr ⟨wide,at19⟩⟩

#print axioms sameSupport
#print axioms exactService
#print axioms exactSlice
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
