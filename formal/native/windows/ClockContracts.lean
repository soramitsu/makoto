/- Arithmetic of the Windows services clocks, conditional on the OS samples.
   FILETIME counts 100 ns intervals since 1601-01-01 UTC. GetTickCount64
   supplies nondecreasing elapsed milliseconds until its own counter wraps. -/
import Std

namespace Windows.ClockContracts

def epoch : Nat := 116444736000000000

-- As in services.c, divide the unsigned samples before signed subtraction.
def unixMs (ticks : Nat) : Int :=
  ↑(ticks / 10000 : Nat) - ↑(epoch / 10000 : Nat)

def unixSeconds (ticks : Nat) : Int :=
  ↑(ticks / 10000000 : Nat) - ↑(epoch / 10000000 : Nat)

-- Lean's division on Int by a positive divisor rounds toward minus infinity.
-- This includes every tick before the Unix epoch.
theorem exact_seconds (ticks : Nat) :
    unixSeconds ticks = (↑ticks - ↑epoch : Int) / 10000000 := by
  unfold unixSeconds epoch
  omega

theorem exact_ms (ticks : Nat) :
    unixMs ticks = (↑ticks - ↑epoch : Int) / 10000 := by
  unfold unixMs epoch
  omega

-- The two conversions must be applied to the same FILETIME sample.
theorem floor_agreement (ticks : Nat) : unixMs ticks / 1000 = unixSeconds ticks := by
  rw [exact_ms, exact_seconds, Int.ediv_ediv_of_nonneg (by decide : (0 : Int) ≤ 10000)]
  rfl

def fitsI64 (n : Int) : Prop := -(2^63) ≤ n ∧ n < 2^63

-- Both casts in each expression and their difference fit in signed 64 bits.
theorem filetime_bounds (ticks : Nat) (sample : ticks < 2^64) :
    fitsI64 (ticks / 10000 : Nat) ∧ fitsI64 (epoch / 10000 : Nat) ∧ fitsI64 (unixMs ticks) ∧
    fitsI64 (ticks / 10000000 : Nat) ∧ fitsI64 (epoch / 10000000 : Nat) ∧
    fitsI64 (unixSeconds ticks) := by
  unfold fitsI64 unixMs unixSeconds epoch
  omega

def steadyMs (ticks : Nat) := ticks &&& (2^63 - 1)

theorem steady_bounds (ticks : Nat) : steadyMs ticks < 2^63 := by
  rw [steadyMs, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

theorem steady_nondecreasing (a b : Nat) (ordered : a ≤ b)
    (noWrap : a / 2^63 = b / 2^63) : steadyMs a ≤ steadyMs b := by
  simp only [steadyMs, Nat.and_two_pow_sub_one_eq_mod]
  omega

example : unixSeconds (epoch - 1) = -1 := by decide
example : steadyMs (2^63 - 1) > steadyMs (2^63) := by decide

end Windows.ClockContracts
