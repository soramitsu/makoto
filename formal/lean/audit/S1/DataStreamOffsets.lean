import DataStreamControl

/-! Integer differences between arbitrary data expressions. Move
    literal offsets to the weight. An unsupported expression remains
    a single vertex whose numeric image is never guessed. -/
namespace Makoto.S1.Raw.Full.Calls.Series.Control.Ranges
open Schema Goal HostLive
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5100000

structure Shift where
  base : Term
  delta : Int

def shift : Term → Shift
  | .int n => ⟨.int 0,n⟩
  | .bin .add x (.int n) | .bin .add (.int n) x =>
    ⟨(shift x).base,(shift x).delta+n⟩
  | .bin .sub x (.int n) =>
    ⟨(shift x).base,(shift x).delta-n⟩
  | x => ⟨x,0⟩

structure Edge where
  src : Term
  dst : Term
  cost : Int

def edge (x y : Term) (slack : Int) : Edge :=
  let a := shift x
  let b := shift y
  ⟨a.base,b.base,b.delta - a.delta + slack⟩

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {x y : Term} {k : Int}

def Edge.Truth (p : Schema.Program) (ρ : Valuation) (e : Edge) :=
  (e.src.val p ρ).num ≤ (e.dst.val p ρ).num + e.cost

theorem numericShift (p : Schema.Program) (ρ : Valuation) (x : Term) :
    (x.val p ρ).num = ((shift x).base.val p ρ).num + (shift x).delta := by
  fun_induction shift x <;>
    simp only [Term.valBin,Term.valInt,Image.numInt,numeric] <;> omega

theorem edgeTruth : (edge x y k).Truth p ρ ↔
    (x.val p ρ).num ≤ (y.val p ρ).num + k := by
  have a := numericShift p ρ x
  have b := numericShift p ρ y
  simp only [Edge.Truth,edge]
  omega

theorem le : (edge x y 0).Truth p ρ ↔ (x.val p ρ).num ≤ (y.val p ρ).num := by
  rw [edgeTruth,Int.add_zero]

theorem lt : (edge x y (-1)).Truth p ρ ↔ (x.val p ρ).num < (y.val p ρ).num := by
  rw [edgeTruth]
  omega

#print axioms numericShift
#print axioms edgeTruth
#print axioms le
#print axioms lt
end Makoto.S1.Raw.Full.Calls.Series.Control.Ranges
