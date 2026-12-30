import DataArithmeticSimple

/-! Discharge comparisons of sums and differences by combining
    independently checked paths. A strict endpoint pays its own slack. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
open Schema Raw.Full
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Calls.Series.Control
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open Ranges

abbrev Edges := List Edge

def path (es : Edges) (rounds : Nat) (x y : Term) (k : Int) : Bool :=
  Ranges.reaches es rounds (Ranges.edge x y k)

def splitOrder (es : Edges) (rounds : Nat) (x y : Term) (k : Int) : Bool :=
  let le := path es rounds
  let z := Term.int 0
  match x,y with
  | .bin .sub a b, .bin .sub c d =>
    (le a c k && le d b 0) || (le a c 0 && le d b k)
  | .bin .add a b, .bin .add c d =>
    (le a c k && le b d 0) || (le a c 0 && le b d k)
  | .bin .sub a b,c =>
    (le a c k && le z b 0) || (le a b k && le z c 0) || le a (.bin .add c b) k
  | a,.bin .sub b c =>
    (le a z k && le c b 0) || (le a z 0 && le c b k) || le (.bin .add a c) b k
  | .bin .add a b,c =>
    le a (.bin .sub c b) k || le b (.bin .sub c a) k ||
    (le a c k && le b z 0) || (le b c k && le a z 0)
  | a,.bin .add b c =>
    le (.bin .sub a c) b k || le (.bin .sub a b) c k ||
    (le a b k && le z c 0) || (le a c k && le z b 0)
  | _,_ => false

def Ordered [Meaning] (p : Schema.Program) (ρ : Valuation) (es : Edges) :=
  ∀ e ∈ es, e.Truth p ρ

variable [Meaning] {p : Schema.Program} {ρ : Valuation} {es : Edges}
    {rounds : Nat} {x y : Term} {k : Int}

theorem along (known : Ordered p ρ es) (ok : path es rounds x y k = true) :
    (x.val p ρ).num ≤ (y.val p ρ).num + k :=
  edgeTruth.mp (Ranges.reached known ok)

theorem orderedSplit (known : Ordered p ρ es) (ok : splitOrder es rounds x y k = true) :
    (x.val p ρ).num ≤ (y.val p ρ).num + k := by
  unfold splitOrder at ok
  dsimp only at ok
  split at ok <;> try contradiction
  all_goals simp only [Bool.or_eq_true,Bool.and_eq_true] at ok
  · rcases ok with ⟨u,v⟩ | ⟨u,v⟩ <;> (have hu := along known u) <;> (have hv := along known v) <;>
      simp only [Term.valBin,Image.numInt,numeric] at * <;> omega
  · rcases ok with ⟨u,v⟩ | ⟨u,v⟩ <;> (have hu := along known u) <;> (have hv := along known v) <;>
      simp only [Term.valBin,Image.numInt,numeric] at * <;> omega
  · rcases ok with (⟨u,v⟩ | ⟨u,v⟩) | u <;> (have hu := along known u) <;> try (have hv := along known v)
    all_goals simp only [Term.valBin,Term.valInt,Image.numInt,numeric] at * <;> omega
  · rcases ok with (⟨u,v⟩ | ⟨u,v⟩) | u <;> (have hu := along known u) <;> try (have hv := along known v)
    all_goals simp only [Term.valBin,Term.valInt,Image.numInt,numeric] at * <;> omega
  · rcases ok with ((u | u) | ⟨u,v⟩) | ⟨u,v⟩ <;> (have hu := along known u) <;> try (have hv := along known v)
    all_goals simp only [Term.valBin,Term.valInt,Image.numInt,numeric] at * <;> omega
  · rcases ok with ((u | u) | ⟨u,v⟩) | ⟨u,v⟩ <;> (have hu := along known u) <;> try (have hv := along known v)
    all_goals simp only [Term.valBin,Term.valInt,Image.numInt,numeric] at * <;> omega

#print axioms along
#print axioms orderedSplit
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive.Arithmetic
