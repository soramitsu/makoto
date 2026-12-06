import Lean
namespace Norito.Release.PrefixFlow

def graph : List (List Nat) := RAW_GRAPH

def live : List Nat := LIVE_PCS

def indexGuards : List Nat := INDEX_GUARDS

def admitted (endFits posFits widthFits : Bool) : List Nat :=
  match endFits,posFits,widthFits with
ADMITTED_SETS

def pruned (endFits posFits widthFits : Bool) (pc : Nat) : List Nat :=
  match pc with
ENTRY_GUARDS
PRUNED_EDGES
  | _ => graph[pc/4]?.getD []

/-- Follow the three input bounds branches and the four data-index comparisons.
    Other conditional branches conservatively retain both successors. -/
def successors (pos end_ len : BitVec 64) (pc : Nat) : List Nat :=
  match pc with
DATA_EDGES
  | _ => pruned (decide (end_≤len)) (decide (pos≤end_)) (decide (8≤end_-pos)) pc

private theorem below (pos end_ len : BitVec 64) (j : Nat) (idx : j<8)
    (fit : end_≤len ∧ pos≤end_ ∧ (8 : BitVec 64)≤end_-pos) :
    pos + BitVec.ofNat 64 j < len := by
  have hp := pos.isLt
  have he := end_.isLt
  have hl := len.isLt
  have a := BitVec.le_def.mp fit.1
  have b := BitVec.le_def.mp fit.2.1
  have c := BitVec.le_def.mp fit.2.2
  have diff : (end_ - pos).toNat = end_.toNat-pos.toNat := by
    rw [BitVec.toNat_sub]
    omega
  rw [diff] at c
  change 8 ≤ _ at c
  apply BitVec.lt_def.mpr
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega


inductive Reaches (pos end_ len : BitVec 64) : Nat → Prop
  | entry : Reaches pos end_ len 0
  | step {pc q} : Reaches pos end_ len pc → q ∈ successors pos end_ len pc → Reaches pos end_ len q

private theorem checked : ∀ a b c : Bool,
    (admitted a b c).contains 0 ∧
    (admitted a b c).all (fun k => (pruned a b c k).all ((admitted a b c).contains ·)) ∧
    (admitted a b c).all (fun k => !indexGuards.contains k || a && b && c) ∧
    (admitted a b c).all live.contains := by decide

theorem coverage (pos end_ len : BitVec 64) (pc : Nat) (trace : Reaches pos end_ len pc) : pc ∈ live := by
  let a := decide (end_≤len)
  let b := decide (pos≤end_)
  let c := decide (8≤end_-pos)
  obtain ⟨entry,closed,bounds,allLive⟩ := checked a b c
  have included : pc ∈ admitted a b c := by
    induction trace with
    | entry => simpa using entry
    | @step k q _ edge ih =>
      have fit (guard : k ∈ indexGuards) : end_≤len ∧ pos≤end_ ∧ (8 : BitVec 64)≤end_-pos := by
        have valid := List.all_eq_true.mp bounds k ih
        simpa [guard,a,b,c,and_assoc] using valid
      have same : successors pos end_ len k = pruned a b c k := by
        unfold successors
        split <;> first | rfl | (apply if_pos; apply below pos end_ len _ (by decide); apply fit; decide)
      rw [same] at edge
      simpa using List.all_eq_true.mp (List.all_eq_true.mp closed k ih) q edge
  simpa using List.all_eq_true.mp allLive pc included

open Lean in
run_cmd do
  for ax in ← collectAxioms ``coverage do
    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
      throwError "unexpected prefix control-flow axiom {ax}"
#print axioms coverage
end Norito.Release.PrefixFlow
