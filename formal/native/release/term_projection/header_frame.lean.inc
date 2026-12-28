namespace FrameWriterSlot
@0@
@1@

def enabled (pairs : List (Bool × Window)) : List Window :=
  pairs.filterMap fun r => if r.1 then some r.2 else none

theorem enabledFits {out cap rows} (h : rows.all (fun r : Bool × Window => !r.1 || fits out cap r.2) = true) :
    (enabled rows).all (fits out cap) = true := by
  induction rows with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨on,w⟩ := hd
    cases on <;> simp_all [enabled]

def domain @2@ : Bool :=
@4@  @5@
def paths @2@ : Bool :=
@4@  @6@
def windows @2@ : List (Bool × Window) :=
@4@  @7@
theorem checked @2@ (valid : domain @3@ = true) :
    paths @3@ = true ∧ (windows @3@).all (fun r => !r.1 || fits out cap r.2) = true := by
  unfold domain at valid
  unfold paths windows fits
  simp only [List.all_cons,List.all_nil]
  bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 300})

theorem savedBytes @2@ (top : Addr)
    (valid : domain @3@ = true) (loan : out+cap ≤ top-8 ∨ top ≤ out)
    (a b : Mem) (trace : Uses (enabled (windows @3@)) a b)
    (p : Addr) (lo : top-8 ≤ p) (hi : p < top) : b p = a p := by
  apply outsideAny trace (enabledFits (checked @3@ valid).2)
  rcases loan with l|r
  · exact Or.inr (Nat.le_trans l lo)
  · exact Or.inl (Nat.lt_of_lt_of_le hi r)
end FrameWriterSlot
open Lean in
run_cmd do
  let allowed ← collectAxioms `FrameWriterSlot.checked
  for dep in ← collectAxioms `FrameWriterSlot.savedBytes do
    unless allowed.contains dep || #[`propext, `Classical.choice, `Quot.sound].contains dep do
      throwError "unexpected frame writer composition dependency"
