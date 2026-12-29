import HostVectorRows
import DataScalarExamples
import DataExampleTranscript

/-! The first four declarations use scalar integer terms. The remaining
    two have guarded byte conditions on each argument and on the output,
    a length precondition and four postconditions. A negative example
    excludes its proposed outcome, leaving all input checks in force. -/
namespace Makoto.S1.HostLive.StaticFlow.CryptoExamples
open Schema Raw Full Goal ExampleGoals
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def array (xs : List Int) : Term :=
  .node (.Array (.Int .U8) xs.length) .list (Goal.chain (xs.map .int))

def slice (p : Schema.Program) (xs : List Int) : Term :=
  (Goal.condition p (.Slice (.Int .U8)) (array xs)).getD (.prop false)

variable {p : Schema.Program} [Meaning] {ρ : Valuation}

private theorem sliced (xs : List Int) (small : xs.length ≤ 3)
    (bytes : xs.all (Data.inRange .U8) = true) (clear : (array xs).clear 0 = true) :
    (slice p xs).holds p ρ := by
  have fit : Fit p true (.Slice (.Int .U8)) ((array xs).val p ρ) := by
    rw [array,Term.valNode,chainVal]
    refine .slice (fun _ => ?_) ?_
    · simp only [List.length_map]
      exact Nat.le_trans small (by unfold most; split <;> decide)
    · intro d mem
      obtain ⟨t,inside,rfl⟩ := List.mem_map.mp mem
      obtain ⟨a,member,rfl⟩ := List.mem_map.mp inside
      rw [Term.valInt]
      exact .int fun _ => List.all_eq_true.mp bytes _ member
  have known : Goal.condition p (.Slice (.Int .U8)) (array xs) = some (slice p xs) := by
    simp [slice,Goal.condition,Goal.conds]
  exact (conditionRight known clear fit.loose).mpr fit

def prefixPlan (p : Schema.Program) (z : Int) (sign : Bool) : Plan :=
  let result := Term.int z
  let a := array [7]
  let width := Term.int 96
  let atI := fun i => WindowRows.atByte a (.int i)
  let range := Term.bin .or (((Term.int (-4095)).le result).and (result.lt (.int 0))) (result.eq width)
  let short := (a.len.lt width).imp (result.lt (.int 0))
  let first := (((Term.int 0).lt a.len).and (a.len.lt width)).imp ((atI 0).eq (atI 0))
  let tail := (Term.bin .gt a.len width).imp ((atI 96).eq (atI 96))
  ⟨[slice p [],slice p [1,2,3],slice p [],slice p [7],result.range .I64,slice p [7],a.len.eq a.len],
    [.bin .ge (array [1,2,3]).len (.int 3)],[range,short,first,tail],sign⟩

theorem prefixValid (z : Int) (sign : Bool) (range : Data.inRange .I64 z = true)
    (agrees : sign = decide (-4095 ≤ z ∧ z < 0)) :
    ∀ t ∈ (prefixPlan p z sign).questions, t.holds p ρ := by
  apply (ExampleGoals.meaning _).mpr
  constructor
  · have a : (slice p []).holds p ρ := sliced _ (by decide) (by decide) (by decide)
    have b : (slice p [1,2,3]).holds p ρ := sliced _ (by decide) (by decide) (by decide)
    have c : (slice p [7]).holds p ρ := sliced _ (by decide) (by decide) (by decide)
    have d : ((Term.int z).range .I64).holds p ρ := rangeHolds.mpr range
    simp only [prefixPlan,List.forall_mem_cons,Term.eq,Term.holdsEq,a,b,c,d]
    simp
  · constructor
    · simp [prefixPlan,array,chainVal]
    · simp [prefixPlan,Term.eq,Term.and,Term.le,Term.lt,Term.imp,array,chainVal,agrees,Image.int]
      omega

structure Item where
  name : String
  slot : Nat
  status : Int
  positive : Bool

def items : List Item :=
  [⟨"@example1",5,0,true⟩,⟨"@example2",5,4,false⟩,
   ⟨"@example3",6,0,true⟩,⟨"@example4",6,1,false⟩,
   ⟨"@example5",7,-22,true⟩,⟨"@example6",7,96,false⟩]

def terms (p : Schema.Program) (i : Item) : List Term :=
  if i.slot = 7 then (prefixPlan p i.status i.positive).questions
  else
    let z := Term.int i.status
    let post := if i.slot = 5 then VectorRows.returns z else (SignRows.returned i.status).conclusion
    [z.range .U8,if i.positive then post else post.not]

private theorem evaluated {ts : List Term}
    (yes : (ts.all fun t => (Scalar.evaluate t).any Scalar.Answer.truth) = true) :
    ∀ t ∈ ts, t.holds p ρ := by
  intro t mem
  obtain ⟨a,ok,truth⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp yes t mem)
  exact (Scalar.agrees ok).2.mpr truth

theorem holds {i : Item} (mem : i ∈ items) : ∀ t ∈ terms p i, t.holds p ρ := by
  simp only [items,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · apply evaluated; simp only [terms,show (5:Nat) ≠ 7 by decide,if_false]; decide
  · apply evaluated; simp only [terms,show (5:Nat) ≠ 7 by decide,if_false]; decide
  · apply evaluated; simp only [terms,show (6:Nat) ≠ 7 by decide,if_false]; decide
  · apply evaluated; simp only [terms,show (6:Nat) ≠ 7 by decide,if_false]; decide
  · exact prefixValid (-22) true (by decide) (by decide)
  · exact prefixValid 96 false (by decide) (by decide)

#print axioms holds
end Makoto.S1.HostLive.StaticFlow.CryptoExamples
