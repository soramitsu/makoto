import EscapeComplete
import DataExampleGoals

/-! The two contract examples of the Windows escape program. Each checks
    the range of the input and result, then asks whether the postcondition
    permits or excludes the proposed result. This proof is independent of
    the proof of the executable. -/
namespace Makoto.S1.Raw.Full.Goal.Package.Escape.Examples
open Schema ExampleGoals
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 65536

@[cbv_eval] private theorem parse0 : "0".toInt? = some 0 := Int.toInt?_repr 0
@[cbv_eval] private theorem parse256 : "256".toInt? = some 256 := Int.toInt?_repr 256
@[cbv_eval] private theorem parse223 : "223".toInt? = some 223 := Int.toInt?_repr 223

private def expected (x y : Int) (positive : Bool) : Plan :=
  ⟨[(Term.int x).range .U8,(Term.int y).range .U8],[],
    [(Term.int y).eq (.word .bxor 8 false (.int x) (.int 32))],positive⟩

def rowsOf (xs : List Schema.Example) : Option (List (List Term)) :=
  xs.mapM (questions program)

private theorem generated :
    rowsOf program.examples = some [(expected 0 32 true).questions,
      (expected 255 255 false).questions] := by cbv

private theorem valid [Meaning] (x y : Int) (positive : Bool) (ρ : Valuation) :
    (∀ t ∈ (expected x y positive).questions, t.holds program ρ) ↔
    Data.inRange .U8 x = true ∧ Data.inRange .U8 y = true ∧
      (y = bitwise .bxor 8 false x 32 ↔ positive = true) := by
  rw [ExampleGoals.meaning]
  simp [expected,rangeHolds,Term.eq,Image.int,and_assoc]

private theorem actual [Meaning] (ρ : Valuation) :
    (∀ t ∈ (expected 0 32 true).questions, t.holds program ρ) ∧
    (∀ t ∈ (expected 255 255 false).questions, t.holds program ρ) := by
  rw [valid,valid]
  decide

/-- The entire example table is present. Neither missing rows nor a failed
    translation can yield a proof of the four questions. -/
def Verified [Meaning] (p : Program) : Prop :=
  ∃ rows, p.examples.mapM (questions p) = some rows ∧ rows.map List.length = [2,2] ∧
    ∀ ρ row, row ∈ rows → ∀ t ∈ row, t.holds p ρ

theorem complete [Meaning] : (∀ p, Represents core p ↔ p = program) ∧ Verified program := by
  refine ⟨uniqueAt decoded,_,generated,rfl,?_⟩
  intro ρ row mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact (actual ρ).1
  · exact (actual ρ).2

/-- Each edit must produce two rows with a false question in each.
    A rendering failure cannot count as such a counterexample. -/
def Refuted [Meaning] (edit : Schema.Example → Schema.Example) : Prop :=
  ∃ rows, rowsOf (program.examples.map edit) = some rows ∧ rows.map List.length = [2,2] ∧
    ∀ ρ row, row ∈ rows → ¬ (∀ t ∈ row, t.holds program ρ)

def reverseSign (e : Schema.Example) := {e with positive := !e.positive}

/-- Propose 255 for 0, and exclude the actual result 223 for 255. -/
def wrongOutcome (e : Schema.Example) :=
  {e with outcome := e.outcome.map fun (v : Spec) => {v with kind := .Int (if e.positive then "255" else "223")}}

/-- Both postcondition tests still succeed after truncation to eight bits.
    The input range check must reject 256 in each case. -/
def badInput (e : Schema.Example) :=
  {e with args := e.args.map fun (a : ExampleArg) => {a with before := {a.before with kind := .Int "256"}}}

private theorem flipped :
    rowsOf (program.examples.map reverseSign) = some [(expected 0 32 false).questions,
      (expected 255 255 true).questions] := by cbv

private theorem changed :
    rowsOf (program.examples.map wrongOutcome) = some [(expected 0 255 true).questions,
      (expected 255 223 false).questions] := by cbv

private theorem outside :
    rowsOf (program.examples.map badInput) = some [(expected 256 32 true).questions,
      (expected 256 255 false).questions] := by cbv

theorem controls [Meaning] : Refuted reverseSign ∧ Refuted wrongOutcome ∧ Refuted badInput := by
  refine ⟨⟨_,flipped,rfl,?_⟩,⟨_,changed,rfl,?_⟩,⟨_,outside,rfl,?_⟩⟩
  all_goals
    intro ρ row mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> rw [valid] <;> decide

theorem missing :
    rowsOf (program.examples.map fun e => {e with outcome := none}) = none := by cbv

#print axioms complete
#print axioms controls
#print axioms missing
end Makoto.S1.Raw.Full.Goal.Package.Escape.Examples
