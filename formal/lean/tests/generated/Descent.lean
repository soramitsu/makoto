import Makoto.Proof.Auto
import MakotoPkg.Goals

open MakotoPkg.Goals

namespace DescentEvidence

-- ledger::sum#d.termination.1 and rank::factorial#d.termination.1
theorem sumPrefix : G9 := by unfold G9; ukehi_auto
theorem factorial : G10 := by unfold G10; ukehi_auto

-- rank::countdown#d.termination.1 and .2, in source order. Both calls
-- inherit the two requires clauses. The first decreases j, the second i.
theorem countdownInner : G11 := by unfold G11; ukehi_auto
theorem countdownReset : G12 := by unfold G12; ukehi_auto

-- rank::bad_let#d.termination.1 and .2. The unused initializer is strict.
theorem repeatedLetCall : ¬ G13 := by
  fail_if_success have : G13 := by unfold G13; ukehi_auto
  intro h
  exact (by decide : ¬ ((1 : Int) < 1)) (h 1 (by decide)).2

theorem descendingLetBody : G14 := by unfold G14; ukehi_auto

-- rank::bad_match#d.termination.1 and .2. Only the call inside the arm
-- has the wildcard's tag fact (the empty conjunction, True).
theorem repeatedScrutineeCall : ¬ G15 := by
  fail_if_success have : G15 := by unfold G15; ukehi_auto
  intro h
  exact (by decide : ¬ ((1 : Int) < 1)) (h 1 (by decide)).2

theorem descendingWildcardArm : G16 := by unfold G16; ukehi_auto

-- math::count and math::match_count substitute their local values in the
-- source goal. Each has a single self-call, at #d.termination.1.
theorem countLet : G17 := by unfold G17; ukehi_auto
theorem matchCountArm : G18 := by unfold G18; ukehi_auto

-- math::{and,or,implies}#d.termination.1 inherits the short-circuit test.
theorem andRhs : G19 := by unfold G19; ukehi_auto
theorem orRhs : G20 := by unfold G20; ukehi_auto
theorem impliesRhs : G21 := by unfold G21; ukehi_auto

-- math::{exists,forall}#d.termination.1 is universal over the opened i,
-- irrespective of which quantifier encloses the call.
theorem existsBody : G22 := by unfold G22; ukehi_auto
theorem forallBody : G23 := by unfold G23; ukehi_auto

end DescentEvidence
