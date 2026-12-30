import HostMixedReceiptLookupAnswer

/-! Represent three copies of an integer option by a tag and an
    integer payload each. The element column is the prelude lookup
    at the original index. These are fresh names in the projected
    arithmetic question, independent of the source variable IDs. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Lookup

open Search

def original (xs : List Int) : List Var :=
  [⟨0,array xs.length,.result⟩,⟨1,opt,.result⟩,⟨2,opt,.result⟩,⟨3,opt,.result⟩]

def fresh (i : Nat) : Var := ⟨i, if i ∈ [4,6,8] then .Bool else .MathInt, .result⟩
def ref (i : Nat) : Term := .var (fresh i).name
def tagV : Term := eq (ref 4) .yes
def idxV := ref 5
def el := ref 10

def names (xs : List Int) := original xs ++ (List.range' 4 7).map fresh

def realize (xs : List Int) (yes : Bool) (i : Int) : Valuation
  | .free 0 _ => values xs
  | .free 4 _ | .free 6 _ | .free 8 _ => .bool yes
  | .free 5 _ | .free 7 _ | .free 9 _ => .int i
  | .free 10 _ => Search.elem (values xs) i
  | _ => .node .none []

theorem actual {p : Schema.Program} (xs : List Int) :
    Fit p false (array xs.length) (values xs) := by
  refine .list (by simp) ?_
  intro x mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact .int (by simp)

theorem read {p : Schema.Program} (xs : List Int) (i : Int) :
    Fit p false .MathInt (Search.elem (values xs) i) := by
  apply Indexed.total
  intro x mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact .math

theorem typed {p : Schema.Program} (xs : List Int) (yes : Bool) (i : Int) :
    Fields.Appropriate p (realize xs yes i) (names xs) := by
  intro v mem
  change v ∈ (⟨0,array xs.length,.result⟩ : Var) :: ⟨1,opt,.result⟩ ::
    ⟨2,opt,.result⟩ :: ⟨3,opt,.result⟩ :: [fresh 4,fresh 5,fresh 6,fresh 7,fresh 8,fresh 9,fresh 10] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact actual xs
  · exact .none
  · exact .none
  · exact .none
  · exact .bool
  · exact .math
  · exact .bool
  · exact .math
  · exact .bool
  · exact .math
  · exact read xs i

theorem status [Meaning] {p : Schema.Program} {xs : List Int} {yes : Bool} {i : Int} :
    tagV.holds p (realize xs yes i) ↔ yes = true := by
  change Image.bool yes = Image.bool true ↔ yes = true
  simp [Image.bool]

end Receipts.Lookup

#print axioms Receipts.Lookup.actual
#print axioms Receipts.Lookup.read
#print axioms Receipts.Lookup.typed
#print axioms Receipts.Lookup.status
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
