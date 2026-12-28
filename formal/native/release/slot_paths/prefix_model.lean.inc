
open Norito.Release.LinkSlotMemory
abbrev Window := Int × Int
def fits (limit : Int) (w : Window) : Bool := decide (0 ≤ w.1 ∧ w.1+w.2 ≤ limit)
inductive Effects (base : Int) (windows : List Window) :
    (Int → BitVec 8) → (Int → BitVec 8) → Prop where
  | done (m) : Effects base windows m m
  | step (used : r ∈ windows) (write : writesWithin a mid (base+r.1) (base+r.1+r.2))
      (rest : Effects base windows mid b) : Effects base windows a b

theorem safe {base limit top w a b} (ok : w.all (fits limit) = true)
    (loan : base+limit ≤ top-8 ∨ top ≤ base) (trace : Effects base w a b) : savedBytes a b top := by
  induction trace with
  | done => intro i _ _; rfl
  | @step r a mid b used write rest ih =>
    have fit := List.all_eq_true.mp ok r used
    simp only [fits,decide_eq_true_eq] at fit
    apply trans _ ih
    apply inLoan write _ loan
    omega
