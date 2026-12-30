import HostFlowDynamicRows
import HostMixedSlots

/-! Split the mixed table at a closed selection of host bodies.
    For the selected rows, one allocator cursor suffices. Only
    actual bodies omitted from the selection need mixed task rules.
    No assumption on the order or cardinality of the body list. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared
open Schema Raw Full Raw.Full.Goal
open HostReserve.VC.Package (slot)
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {slots : List Nat} {drivers : Drivers}
    {i next : Nat} {full : Bool}

def remaining (p : Schema.Program) (slots : List Nat) :=
  (slotsOf p).filter fun i => !slots.contains i

theorem pending : i ∈ remaining p slots ↔
    (∃ f code, p.fns[i]? = some f ∧ f.body = some code) ∧ i ∉ slots := by
  simp only [remaining,List.mem_filter]
  refine and_congr ?_ (by simp)
  constructor
  · intro present
    obtain ⟨⟨f,j⟩,kept,rfl⟩ := List.mem_map.mp present
    obtain ⟨idx,yes⟩ := List.mem_filter.mp kept
    have hit : p.fns[j]? = some f := List.mem_zipIdx_iff_getElem?.mp idx
    obtain ⟨code,body⟩ := Option.isSome_iff_exists.mp (show f.body.isSome = true from yes)
    exact ⟨f,code,hit,body⟩
  · rintro ⟨f,code,idx,body⟩
    exact bodyIndex idx body

def Rest [Meaning] (p : Schema.Program) (slots : List Nat) (next : Nat) (drivers : Drivers) :=
  ∀ i ∈ remaining p slots, Row p next drivers i

theorem divide [Meaning] (checked : selection p slots = true)
    (decl : HostReserve.Bridge.declarations p = true) (ready : Uniform slots p) :
    Coverage.AllGoals p next drivers ↔ Rest p slots next drivers := by
  rw [Coverage.Transcript.rows]
  refine ⟨fun all i _ => all i,?_⟩
  intro left i
  by_cases chosen : i ∈ slots
  · exact Coverage.Transcript.ordinary ((rowsIff checked decl next).mp ready i chosen)
  intro f code idx body
  exact left i (pending.mpr ⟨⟨f,code,idx,body⟩,chosen⟩) f code idx body

theorem atCursor [Meaning] (ok : inspect bs full = some (p,slots))
    (tested : ∀ i ∈ slots, slot HostReserve.VC.Bound.verified p next i) :
    Uniform slots p ∧
    ∀ (cursor : Nat) (d : Drivers),
      (Coverage.AllGoals p cursor d ↔ Rest p slots cursor d) ∧
      (Rest p slots cursor d → Coverage.Correct bs p cursor d) := by
  obtain ⟨read,_,checked,decl,_⟩ := inspected ok
  have ready := (rowsIff checked decl next).mpr tested
  exact ⟨ready,fun _ _ => ⟨divide checked decl ready,fun left =>
    Coverage.table read ((divide checked decl ready).mpr left)⟩⟩

#print axioms pending
#print axioms divide
#print axioms atCursor
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared
