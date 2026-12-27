import DataScalarExamples
import DataExampleTranscript

/-! Exact plans for the ten TLS contract examples. The integer examples
    use the scalar evaluator. In the four slice cases the checks include
    element bounds, and a mutable output keeps its original length. -/
namespace Makoto.S1.HostLive.StaticFlow.TlsExamples
open Schema Raw Full Goal ExampleGoals
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

inductive Input where
  | size (n : Int)
  | credential
  | upgrade
  | serve

structure Item where
  name : String
  input : Input
  status : Int
  positive : Bool

def items : List Item :=
  [⟨"@example1",.size (-2),0,true⟩,⟨"@example2",.size 0,-22,true⟩,
   ⟨"@example3",.size 33,0,false⟩,⟨"@example4",.size 32,32,true⟩,
   ⟨"@example5",.credential,0,true⟩,⟨"@example6",.credential,1,false⟩,
   ⟨"@example7",.upgrade,-71,true⟩,⟨"@example8",.upgrade,1,false⟩,
   ⟨"@example9",.serve,0,true⟩,⟨"@example10",.serve,19,false⟩]

def array (xs : List Int) : Term :=
  .node (.Array (.Int .U8) xs.length) .list (Goal.chain (xs.map .int))

def slice (p : Schema.Program) (xs : List Int) : Term :=
  (Goal.condition p (.Slice (.Int .U8)) (array xs)).getD (.prop false)

def expected (p : Schema.Program) (i : Item) : Plan :=
  let z := Term.int i.status
  let zero := Term.int 0
  match i.input with
  | .size n =>
    let x := Term.int n
    let y := Term.int 32
    let missing := Term.int (-2)
    let bad := (x.ne missing).and (.bin .or (x.le zero) (.bin .gt x y))
    let good := (zero.lt x).and (x.le y)
    ⟨[x.range .I64,y.range .Usize,z.range .I64],[],
      [z.le y,.bin .iff (z.eq zero) (x.eq missing),bad.imp (z.eq (.int (-22))),good.imp (z.eq x)],
      i.positive⟩
  | .credential =>
    let n := (array []).len
    ⟨[slice p [65],slice p [],z.range .I64,slice p [],n.eq n],[],
      [.bin .or (z.eq (.int (-22))) ((zero.le z).and (z.le n))],i.positive⟩
  | .upgrade =>
    ⟨[(Term.int 1).range .I64,(Term.int 86).range .U8,slice p [65],z.range .I64],[],
      [((Term.int (-4095)).le z).and (z.le zero)],i.positive⟩
  | .serve =>
    ⟨[(Term.int 83).range .U8,z.range .U8],[],
      [.bin .or (z.eq zero) (((Term.int 20).le z).and (z.le (.int 26)))],i.positive⟩

def terms (p : Schema.Program) (i : Item) := (expected p i).questions

variable {p : Schema.Program} [Meaning] {ρ : Valuation}

private theorem sliced (xs : List Int) (small : xs.length ≤ 1)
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

private theorem credential (name : String) (z : Int) (sign : Bool) (range : Data.inRange .I64 z = true)
    (agrees : sign = decide (z = -22 ∨ z = 0)) :
    ∀ t ∈ terms p ⟨name,.credential,z,sign⟩, t.holds p ρ := by
  apply (ExampleGoals.meaning _).mpr
  have a : (slice p []).holds p ρ := sliced _ (by decide) (by decide) (by decide)
  have b : (slice p [65]).holds p ρ := sliced _ (by decide) (by decide) (by decide)
  have c : ((Term.int z).range .I64).holds p ρ := rangeHolds.mpr range
  constructor
  · simp [expected,a,b,c,Term.eq]
  · simp [expected,Term.eq,Term.and,Term.le,array,chainVal,agrees,Image.int]
    omega

private theorem upgrade (name : String) (z : Int) (sign : Bool) (range : Data.inRange .I64 z = true)
    (agrees : sign = decide (-4095 ≤ z ∧ z ≤ 0)) :
    ∀ t ∈ terms p ⟨name,.upgrade,z,sign⟩, t.holds p ρ := by
  apply (ExampleGoals.meaning _).mpr
  have a : (slice p [65]).holds p ρ := sliced _ (by decide) (by decide) (by decide)
  have b : ((Term.int 1).range .I64).holds p ρ := rangeHolds.mpr (show Data.inRange .I64 1 = true by decide)
  have c : ((Term.int 86).range .U8).holds p ρ := rangeHolds.mpr (show Data.inRange .U8 86 = true by decide)
  have d : ((Term.int z).range .I64).holds p ρ := rangeHolds.mpr range
  constructor
  · simp [expected,a,b,c,d]
  · simp [expected,Term.and,Term.le,agrees]

private theorem evaluated {ts : List Term}
    (yes : (ts.all fun t => (Scalar.evaluate t).any Scalar.Answer.truth) = true) :
    ∀ t ∈ ts, t.holds p ρ := by
  intro t mem
  obtain ⟨a,ok,truth⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp yes t mem)
  exact (Scalar.agrees ok).2.mpr truth

theorem holds {i : Item} (mem : i ∈ items) : ∀ t ∈ terms p i, t.holds p ρ := by
  simp only [items,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply evaluated; simp only [terms,expected]; decide
  · apply evaluated; simp only [terms,expected]; decide
  · apply evaluated; simp only [terms,expected]; decide
  · apply evaluated; simp only [terms,expected]; decide
  · exact credential _ 0 true (by decide) (by decide)
  · exact credential _ 1 false (by decide) (by decide)
  · exact upgrade _ (-71) true (by decide) (by decide)
  · exact upgrade _ 1 false (by decide) (by decide)
  · apply evaluated; simp only [terms,expected]; decide
  · apply evaluated; simp only [terms,expected]; decide

#print axioms holds
end Makoto.S1.HostLive.StaticFlow.TlsExamples
