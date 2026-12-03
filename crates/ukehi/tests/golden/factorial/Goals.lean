import MakotoPkg.Defs

namespace MakotoPkg.Goals

def G1 : Prop :=
  ∀ (x0_n : Int) (t0_0 : Bool),
    (h1 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (18446744073709551615 : Int))) →
    (h2 : x0_n ≤ (20 : Int)) →
    (h3 : t0_0 = (decide (x0_n = (0 : Int)))) →
    (h4 : t0_0 = true) →
    (1 : Int) ≥ (1 : Int)

def G2 : Prop :=
  ∀ (x0_n : Int) (t0_0 : Bool),
    (h1 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (18446744073709551615 : Int))) →
    (h2 : x0_n ≤ (20 : Int)) →
    (h3 : t0_0 = (decide (x0_n = (0 : Int)))) →
    (h4 : t0_0 = false) →
    ((0 : Int) ≤ (x0_n - (1 : Int))) ∧ ((x0_n - (1 : Int)) ≤ (18446744073709551615 : Int))

def G3 : Prop :=
  ∀ (x0_n : Int) (t0_0 : Bool) (t1_0 : Int),
    (h1 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (18446744073709551615 : Int))) →
    (h2 : x0_n ≤ (20 : Int)) →
    (h3 : t0_0 = (decide (x0_n = (0 : Int)))) →
    (h4 : t0_0 = false) →
    (h5 : t1_0 = (x0_n - (1 : Int))) →
    (h6 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    t1_0 ≤ (20 : Int)

def G4 : Prop :=
  ∀ (x0_n : Int) (t0_0 : Bool) (t1_0 : Int),
    (h1 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (18446744073709551615 : Int))) →
    (h2 : x0_n ≤ (20 : Int)) →
    (h3 : t0_0 = (decide (x0_n = (0 : Int)))) →
    (h4 : t0_0 = false) →
    (h5 : t1_0 = (x0_n - (1 : Int))) →
    (h6 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    ((0 : Int) ≤ x0_n) ∧ (t1_0 < x0_n)

def G5 : Prop :=
  ∀ (x0_n : Int) (t0_0 : Bool) (t1_0 : Int) (cr4 : Int) (t2_0 : Int) (x0_r : Int),
    (h1 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (18446744073709551615 : Int))) →
    (h2 : x0_n ≤ (20 : Int)) →
    (h3 : t0_0 = (decide (x0_n = (0 : Int)))) →
    (h4 : t0_0 = false) →
    (h5 : t1_0 = (x0_n - (1 : Int))) →
    (h6 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h7 : ((0 : Int) ≤ cr4) ∧ (cr4 ≤ (18446744073709551615 : Int))) →
    (h8 : cr4 ≥ (1 : Int)) →
    (h9 : t2_0 = cr4) →
    (h10 : x0_r = t2_0) →
    (h11 : ((0 : Int) ≤ x0_r) ∧ (x0_r ≤ (18446744073709551615 : Int))) →
    ((0 : Int) ≤ (x0_n * x0_r)) ∧ ((x0_n * x0_r) ≤ (18446744073709551615 : Int))

def G6 : Prop :=
  ∀ (x0_n : Int) (t0_0 : Bool) (t1_0 : Int) (cr4 : Int) (t2_0 : Int) (x0_r : Int) (t3_0 : Int),
    (h1 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (18446744073709551615 : Int))) →
    (h2 : x0_n ≤ (20 : Int)) →
    (h3 : t0_0 = (decide (x0_n = (0 : Int)))) →
    (h4 : t0_0 = false) →
    (h5 : t1_0 = (x0_n - (1 : Int))) →
    (h6 : ((0 : Int) ≤ t1_0) ∧ (t1_0 ≤ (18446744073709551615 : Int))) →
    (h7 : ((0 : Int) ≤ cr4) ∧ (cr4 ≤ (18446744073709551615 : Int))) →
    (h8 : cr4 ≥ (1 : Int)) →
    (h9 : t2_0 = cr4) →
    (h10 : x0_r = t2_0) →
    (h11 : ((0 : Int) ≤ x0_r) ∧ (x0_r ≤ (18446744073709551615 : Int))) →
    (h12 : t3_0 = (x0_n * x0_r)) →
    (h13 : ((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))) →
    t3_0 ≥ (1 : Int)

def G7 : Prop :=
  (0 : Int) ≤ (20 : Int)

def G8 : Prop :=
  ∀ (cr0 : Int) (t0_0 : Int),
    (h1 : ((0 : Int) ≤ cr0) ∧ (cr0 ≤ (18446744073709551615 : Int))) →
    (h2 : cr0 ≥ (1 : Int)) →
    (h3 : t0_0 = cr0) →
    (5 : Int) ≤ (20 : Int)

def G9 : Prop :=
  ∀ (cr0 : Int) (t0_0 : Int) (cr3 : Int) (t1_0 : Int),
    (h1 : ((0 : Int) ≤ cr0) ∧ (cr0 ≤ (18446744073709551615 : Int))) →
    (h2 : cr0 ≥ (1 : Int)) →
    (h3 : t0_0 = cr0) →
    (h4 : ((0 : Int) ≤ cr3) ∧ (cr3 ≤ (18446744073709551615 : Int))) →
    (h5 : cr3 ≥ (1 : Int)) →
    (h6 : t1_0 = cr3) →
    (20 : Int) ≤ (20 : Int)

end MakotoPkg.Goals
