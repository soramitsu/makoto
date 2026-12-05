import MakotoPkg.Defs

namespace MakotoPkg.Goals

def G1 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = true) →
    (false = true) → ((x0_from = (x0_from - x0_amount)) ∧ (x0_to = (x0_to + x0_amount)))

def G2 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = true) →
    (¬(false = true)) → ((x0_from = x0_from) ∧ (x0_to = x0_to))

def G3 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = true) →
    (false = true) ↔ ((x0_from ≥ x0_amount) ∧ ((x0_to + x0_amount) ≤ (18446744073709551615 : Int)))

def G4 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = true) →
    (x0_from + x0_to) = (x0_from + x0_to)

def G5 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = false) →
    ((0 : Int) ≤ ((18446744073709551615 : Int) - x0_amount)) ∧ (((18446744073709551615 : Int) - x0_amount) ≤ (18446744073709551615 : Int))

def G6 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Bool),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = false) →
    (h6 : t1_0 = ((18446744073709551615 : Int) - x0_amount)) →
    (h7 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h8 : t2_0 = (decide (x0_to > t1_0))) →
    (h9 : t2_0 = true) →
    (false = true) → ((x0_from = (x0_from - x0_amount)) ∧ (x0_to = (x0_to + x0_amount)))

def G7 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Bool),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = false) →
    (h6 : t1_0 = ((18446744073709551615 : Int) - x0_amount)) →
    (h7 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h8 : t2_0 = (decide (x0_to > t1_0))) →
    (h9 : t2_0 = true) →
    (¬(false = true)) → ((x0_from = x0_from) ∧ (x0_to = x0_to))

def G8 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Bool),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = false) →
    (h6 : t1_0 = ((18446744073709551615 : Int) - x0_amount)) →
    (h7 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h8 : t2_0 = (decide (x0_to > t1_0))) →
    (h9 : t2_0 = true) →
    (false = true) ↔ ((x0_from ≥ x0_amount) ∧ ((x0_to + x0_amount) ≤ (18446744073709551615 : Int)))

def G9 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Bool),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = false) →
    (h6 : t1_0 = ((18446744073709551615 : Int) - x0_amount)) →
    (h7 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h8 : t2_0 = (decide (x0_to > t1_0))) →
    (h9 : t2_0 = true) →
    (x0_from + x0_to) = (x0_from + x0_to)

def G10 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Bool),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = false) →
    (h6 : t1_0 = ((18446744073709551615 : Int) - x0_amount)) →
    (h7 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h8 : t2_0 = (decide (x0_to > t1_0))) →
    (h9 : t2_0 = false) →
    ((0 : Int) ≤ (x0_from - x0_amount)) ∧ ((x0_from - x0_amount) ≤ (18446744073709551615 : Int))

def G11 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Bool) (t3_0 : Int) (x1_from : Int),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = false) →
    (h6 : t1_0 = ((18446744073709551615 : Int) - x0_amount)) →
    (h7 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h8 : t2_0 = (decide (x0_to > t1_0))) →
    (h9 : t2_0 = false) →
    (h10 : t3_0 = (x0_from - x0_amount)) →
    (h11 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h12 : x1_from = t3_0) →
    (h13 : ((0 : Int) ≤ x1_from) ∧ (x1_from ≤ (18446744073709551615 : Int))) →
    ((0 : Int) ≤ (x0_to + x0_amount)) ∧ ((x0_to + x0_amount) ≤ (18446744073709551615 : Int))

def G12 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Bool) (t3_0 : Int) (x1_from : Int) (t4_0 : Int) (x1_to : Int),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = false) →
    (h6 : t1_0 = ((18446744073709551615 : Int) - x0_amount)) →
    (h7 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h8 : t2_0 = (decide (x0_to > t1_0))) →
    (h9 : t2_0 = false) →
    (h10 : t3_0 = (x0_from - x0_amount)) →
    (h11 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h12 : x1_from = t3_0) →
    (h13 : ((0 : Int) ≤ x1_from) ∧ (x1_from ≤ (18446744073709551615 : Int))) →
    (h14 : t4_0 = (x0_to + x0_amount)) →
    (h15 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (18446744073709551615 : Int))) →
    (h16 : x1_to = t4_0) →
    (h17 : ((0 : Int) ≤ x1_to) ∧ (x1_to ≤ (18446744073709551615 : Int))) →
    (true = true) → ((x1_from = (x0_from - x0_amount)) ∧ (x1_to = (x0_to + x0_amount)))

def G13 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Bool) (t3_0 : Int) (x1_from : Int) (t4_0 : Int) (x1_to : Int),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = false) →
    (h6 : t1_0 = ((18446744073709551615 : Int) - x0_amount)) →
    (h7 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h8 : t2_0 = (decide (x0_to > t1_0))) →
    (h9 : t2_0 = false) →
    (h10 : t3_0 = (x0_from - x0_amount)) →
    (h11 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h12 : x1_from = t3_0) →
    (h13 : ((0 : Int) ≤ x1_from) ∧ (x1_from ≤ (18446744073709551615 : Int))) →
    (h14 : t4_0 = (x0_to + x0_amount)) →
    (h15 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (18446744073709551615 : Int))) →
    (h16 : x1_to = t4_0) →
    (h17 : ((0 : Int) ≤ x1_to) ∧ (x1_to ≤ (18446744073709551615 : Int))) →
    (¬(true = true)) → ((x1_from = x0_from) ∧ (x1_to = x0_to))

def G14 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Bool) (t3_0 : Int) (x1_from : Int) (t4_0 : Int) (x1_to : Int),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = false) →
    (h6 : t1_0 = ((18446744073709551615 : Int) - x0_amount)) →
    (h7 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h8 : t2_0 = (decide (x0_to > t1_0))) →
    (h9 : t2_0 = false) →
    (h10 : t3_0 = (x0_from - x0_amount)) →
    (h11 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h12 : x1_from = t3_0) →
    (h13 : ((0 : Int) ≤ x1_from) ∧ (x1_from ≤ (18446744073709551615 : Int))) →
    (h14 : t4_0 = (x0_to + x0_amount)) →
    (h15 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (18446744073709551615 : Int))) →
    (h16 : x1_to = t4_0) →
    (h17 : ((0 : Int) ≤ x1_to) ∧ (x1_to ≤ (18446744073709551615 : Int))) →
    (true = true) ↔ ((x0_from ≥ x0_amount) ∧ ((x0_to + x0_amount) ≤ (18446744073709551615 : Int)))

def G15 : Prop :=
  ∀ (x0_from : Int) (x0_to : Int) (x0_amount : Int) (t0_0 : Bool) (t1_0 : Int) (t2_0 : Bool) (t3_0 : Int) (x1_from : Int) (t4_0 : Int) (x1_to : Int),
    (h1 : ((0 : Int) ≤ x0_from) ∧ (x0_from ≤ (18446744073709551615 : Int))) →
    (h2 : ((0 : Int) ≤ x0_to) ∧ (x0_to ≤ (18446744073709551615 : Int))) →
    (h3 : ((0 : Int) ≤ x0_amount) ∧ (x0_amount ≤ (18446744073709551615 : Int))) →
    (h4 : t0_0 = (decide (x0_from < x0_amount))) →
    (h5 : t0_0 = false) →
    (h6 : t1_0 = ((18446744073709551615 : Int) - x0_amount)) →
    (h7 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h8 : t2_0 = (decide (x0_to > t1_0))) →
    (h9 : t2_0 = false) →
    (h10 : t3_0 = (x0_from - x0_amount)) →
    (h11 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    (h12 : x1_from = t3_0) →
    (h13 : ((0 : Int) ≤ x1_from) ∧ (x1_from ≤ (18446744073709551615 : Int))) →
    (h14 : t4_0 = (x0_to + x0_amount)) →
    (h15 : ((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (18446744073709551615 : Int))) →
    (h16 : x1_to = t4_0) →
    (h17 : ((0 : Int) ≤ x1_to) ∧ (x1_to ≤ (18446744073709551615 : Int))) →
    (x1_from + x1_to) = (x0_from + x0_to)

def G16 : Prop :=
  ∀ (x0_x : Int) (x0_y : Int) (cr2 : Bool) (cw2_0 : Int) (cw2_1 : Int) (x1_x : Int) (x1_y : Int) (t0_0 : Bool) (x0_ok : Bool),
    (h1 : x0_x = (50 : Int)) →
    (h2 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (18446744073709551615 : Int))) →
    (h3 : x0_y = (50 : Int)) →
    (h4 : ((0 : Int) ≤ x0_y) ∧ (x0_y ≤ (18446744073709551615 : Int))) →
    (h5 : ((0 : Int) ≤ cw2_0) ∧ (cw2_0 ≤ (18446744073709551615 : Int))) →
    (h6 : ((0 : Int) ≤ cw2_1) ∧ (cw2_1 ≤ (18446744073709551615 : Int))) →
    (h7 : (cr2 = true) → ((cw2_0 = (x0_x - (20 : Int))) ∧ (cw2_1 = (x0_y + (20 : Int))))) →
    (h8 : (¬(cr2 = true)) → ((cw2_0 = x0_x) ∧ (cw2_1 = x0_y))) →
    (h9 : (cr2 = true) ↔ ((x0_x ≥ (20 : Int)) ∧ ((x0_y + (20 : Int)) ≤ (18446744073709551615 : Int)))) →
    (h10 : (cw2_0 + cw2_1) = (x0_x + x0_y)) →
    (h11 : x1_x = cw2_0) →
    (h12 : x1_y = cw2_1) →
    (h13 : t0_0 = cr2) →
    (h14 : x0_ok = t0_0) →
    x0_ok = true

def G17 : Prop :=
  ∀ (x0_x : Int) (x0_y : Int) (cr2 : Bool) (cw2_0 : Int) (cw2_1 : Int) (x1_x : Int) (x1_y : Int) (t0_0 : Bool) (x0_ok : Bool),
    (h1 : x0_x = (50 : Int)) →
    (h2 : ((0 : Int) ≤ x0_x) ∧ (x0_x ≤ (18446744073709551615 : Int))) →
    (h3 : x0_y = (50 : Int)) →
    (h4 : ((0 : Int) ≤ x0_y) ∧ (x0_y ≤ (18446744073709551615 : Int))) →
    (h5 : ((0 : Int) ≤ cw2_0) ∧ (cw2_0 ≤ (18446744073709551615 : Int))) →
    (h6 : ((0 : Int) ≤ cw2_1) ∧ (cw2_1 ≤ (18446744073709551615 : Int))) →
    (h7 : (cr2 = true) → ((cw2_0 = (x0_x - (20 : Int))) ∧ (cw2_1 = (x0_y + (20 : Int))))) →
    (h8 : (¬(cr2 = true)) → ((cw2_0 = x0_x) ∧ (cw2_1 = x0_y))) →
    (h9 : (cr2 = true) ↔ ((x0_x ≥ (20 : Int)) ∧ ((x0_y + (20 : Int)) ≤ (18446744073709551615 : Int)))) →
    (h10 : (cw2_0 + cw2_1) = (x0_x + x0_y)) →
    (h11 : x1_x = cw2_0) →
    (h12 : x1_y = cw2_1) →
    (h13 : t0_0 = cr2) →
    (h14 : x0_ok = t0_0) →
    (h15 : x0_ok = true) →
    (x1_x + x1_y) = (100 : Int)

def G18 : Prop :=
  (((0 : Int) ≤ (100 : Int)) ∧ ((100 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (5 : Int)) ∧ ((5 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (30 : Int)) ∧ ((30 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (70 : Int)) ∧ ((70 : Int) ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ (35 : Int)) ∧ ((35 : Int) ≤ (18446744073709551615 : Int))))))

def G19 : Prop :=
  ((true = true) → (((70 : Int) = ((100 : Int) - (30 : Int))) ∧ ((35 : Int) = ((5 : Int) + (30 : Int))))) ∧ (((¬(true = true)) → (((70 : Int) = (100 : Int)) ∧ ((35 : Int) = (5 : Int)))) ∧ (((true = true) ↔ (((100 : Int) ≥ (30 : Int)) ∧ (((5 : Int) + (30 : Int)) ≤ (18446744073709551615 : Int)))) ∧ (((70 : Int) + (35 : Int)) = ((100 : Int) + (5 : Int)))))

def G20 : Prop :=
  (((0 : Int) ≤ (100 : Int)) ∧ ((100 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (5 : Int)) ∧ ((5 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (30 : Int)) ∧ ((30 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (70 : Int)) ∧ ((70 : Int) ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ (35 : Int)) ∧ ((35 : Int) ≤ (18446744073709551615 : Int))))))

def G21 : Prop :=
  ¬(((false = true) → (((70 : Int) = ((100 : Int) - (30 : Int))) ∧ ((35 : Int) = ((5 : Int) + (30 : Int))))) ∧ (((¬(false = true)) → (((70 : Int) = (100 : Int)) ∧ ((35 : Int) = (5 : Int)))) ∧ (((false = true) ↔ (((100 : Int) ≥ (30 : Int)) ∧ (((5 : Int) + (30 : Int)) ≤ (18446744073709551615 : Int)))) ∧ (((70 : Int) + (35 : Int)) = ((100 : Int) + (5 : Int))))))

def G22 : Prop :=
  (((0 : Int) ≤ (10 : Int)) ∧ ((10 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (5 : Int)) ∧ ((5 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (30 : Int)) ∧ ((30 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (10 : Int)) ∧ ((10 : Int) ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ (5 : Int)) ∧ ((5 : Int) ≤ (18446744073709551615 : Int))))))

def G23 : Prop :=
  ((false = true) → (((10 : Int) = ((10 : Int) - (30 : Int))) ∧ ((5 : Int) = ((5 : Int) + (30 : Int))))) ∧ (((¬(false = true)) → (((10 : Int) = (10 : Int)) ∧ ((5 : Int) = (5 : Int)))) ∧ (((false = true) ↔ (((10 : Int) ≥ (30 : Int)) ∧ (((5 : Int) + (30 : Int)) ≤ (18446744073709551615 : Int)))) ∧ (((10 : Int) + (5 : Int)) = ((10 : Int) + (5 : Int)))))

def G24 : Prop :=
  (((0 : Int) ≤ (100 : Int)) ∧ ((100 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (5 : Int)) ∧ ((5 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (30 : Int)) ∧ ((30 : Int) ≤ (18446744073709551615 : Int))) ∧ ((((0 : Int) ≤ (71 : Int)) ∧ ((71 : Int) ≤ (18446744073709551615 : Int))) ∧ (((0 : Int) ≤ (35 : Int)) ∧ ((35 : Int) ≤ (18446744073709551615 : Int))))))

def G25 : Prop :=
  ¬(((true = true) → (((71 : Int) = ((100 : Int) - (30 : Int))) ∧ ((35 : Int) = ((5 : Int) + (30 : Int))))) ∧ (((¬(true = true)) → (((71 : Int) = (100 : Int)) ∧ ((35 : Int) = (5 : Int)))) ∧ (((true = true) ↔ (((100 : Int) ≥ (30 : Int)) ∧ (((5 : Int) + (30 : Int)) ≤ (18446744073709551615 : Int)))) ∧ (((71 : Int) + (35 : Int)) = ((100 : Int) + (5 : Int))))))

end MakotoPkg.Goals
