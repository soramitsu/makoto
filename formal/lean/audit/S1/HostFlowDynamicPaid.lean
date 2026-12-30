import HostFlowDynamicPortable

/-! Convert the checked parts one body at a time. This permits the
    tasks left by discovery to supply semantic evidence, even when
    they have no finite checkpoint or scheduler ranking. -/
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

variable {i : Nat}

theorem paid [m : Meaning] (law : Raw.Full.Goal.Follows p m)
    (read : decodeAll bs = some p)
    (ordered : ∀ model, Raw.Full.Goal.Follows p model → @Ordered model p t)
    (ok : validGroups p plan = true)
    (done : CallsToLeaf.pending p plan.groups i = false) : Row p next drivers i := by
  have decl := declarations ok
  simp only [validGroups,Bool.and_eq_true] at ok
  obtain ⟨⟨ordinary,extra⟩,paths⟩ := ok
  rw [groups,Pairs.pending,Pairs.pending] at done
  simp only [CallsToLeaf.pending,Loops.pending] at done
  cases h : openAt p plan.ordinary i with
  | false => exact row (ordered m law) ordinary h
  | true =>
    apply Coverage.Transcript.ordinary
    cases loop : Loops.inspect p i with
    | some gs => exact Loops.allocation read decl ordered loop next
    | none =>
      cases leaf : CallsToLeaf.found p i with
      | true => exact CallsToLeaf.allocation law decl ordered leaf next
      | false =>
        cases pair : member plan.composed i with
        | true =>
          obtain ⟨ids,inside,yes⟩ := List.any_eq_true.mp pair
          obtain ⟨hosts,heap⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ordinary).1
          exact Pairs.allocation (ordered m law) (List.all_eq_true.mp extra ids inside)
            hosts heap yes next
        | false =>
          have root : i ∈ Split.Chain.roots plan.paths := by
            simp only [h,loop,leaf,pair] at done
            simpa [member] using done
          obtain ⟨⟨j,rest⟩,inside,rfl⟩ := List.mem_map.mp root
          have pass : Split.Chain.supported p j rest = true := List.all_eq_true.mp paths (j,rest) inside
          simp only [Split.Chain.supported,Bool.or_eq_true] at pass
          rcases pass with (direct | reader) | retry
          · exact Split.Chain.allocation law decl ordered direct next
          · exact HostReserve.VC.Package.slotIff.mp
              (EchoReserve.reserve decl (Split.Chain.Borrowed.uniform law ordered reader) next)
          exact Split.Chain.Retry.allocation decl retry next

#print axioms paid
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
