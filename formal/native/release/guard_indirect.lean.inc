namespace Norito.Release.GuardWrites

abbrev Mem := Nat → UInt8

structure Range where
  -- The starting address is the entry stack pointer minus this displacement.
  belowSP : Nat
  size : Nat
  deriving DecidableEq

def fits (frame : Nat) (r : Range) := r.size ≤ r.belowSP && r.belowSP ≤ frame

def misses (guard : Nat) (r : Range) : Bool :=
  r.size == 0 || guard+r.size ≤ r.belowSP || r.belowSP+8 ≤ guard

-- A callee can write arbitrary values anywhere in its exclusive loan,
-- including unobserved aggregate padding, as well as its own lower stack frames.
def Confined (sp depth : Nat) (r : Range) (before after : Mem) : Prop :=
  ∀ i, sp-depth ≤ i → ¬(sp-r.belowSP ≤ i ∧ i < sp-r.belowSP+r.size) → after i = before i

inductive Effects (sp depth : Nat) : List Range → Mem → Mem → Prop
  | stop (m) : Effects sp depth [] m m
  | next {r rs m partialMem finalMem} :
    Confined sp depth r m partialMem → Effects sp depth rs partialMem finalMem →
    Effects sp depth (r::rs) m finalMem

theorem intact (sp frame guard : Nat) (stack : frame ≤ sp) (guardBounds : 8 ≤ guard ∧ guard ≤ frame)
    {rs : List Range} {before after : Mem} (effects : Effects sp frame rs before after)
    (safe : rs.all (fun r => fits frame r && misses guard r) = true) :
    ∀ j, j < 8 → after (sp-guard+j) = before (sp-guard+j) := by
  induction effects with
  | stop => simp
  | @next r rest m intermediate last single _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at safe
    intro j hj
    rw [ih safe.2 j hj]
    apply single _ (by omega)
    obtain ⟨⟨bounds,apart⟩,_⟩ := safe
    simp only [fits, misses, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at bounds apart
    omega

end Norito.Release.GuardWrites
