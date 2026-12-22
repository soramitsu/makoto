import ForestSyntax

/-! Check an entire half-open interval of counters in one traversal.
Within one call the upper endpoint is largest at its last counter.
Split the interval at each guard, reusing the full incoming interval
for the continuation. Empty intervals never evaluate a range. -/
namespace Makoto.S1.Forest

def Code.intervalOK (ns : List Nat) (lo hi : Nat) : Code → Bool
  | .done => true
  | .call g more => decide (hi ≤ lo) ||
      (decide (g.Fits ns (hi-1)) && more.intervalOK ns lo hi)
  | .branch t y z more => decide (hi ≤ lo) ||
      (y.intervalOK ns lo (min hi t) && z.intervalOK ns (max lo t) hi &&
       more.intervalOK ns lo hi)

def Shape.intervalOK (q : Shape) :=
  decide q.form.Ok && q.code.intervalOK q.sizes 0 q.form.count

variable {ns : List Nat} {j k : Nat}

theorem Arg.fits_mono {a : Arg} (fit : a.Fits ns k) (le : j ≤ k) : a.Fits ns j :=
  ⟨fit.1,Nat.le_trans (Nat.add_le_add_right le _) fit.2⟩

theorem Call.fits_mono {g : Call} (fit : g.Fits ns k) (le : j ≤ k) : g.Fits ns j :=
  ⟨Arg.fits_mono fit.1 le,Arg.fits_mono fit.2.1 le,Arg.fits_mono fit.2.2 le⟩

theorem Code.interval_iff (c : Code) (lo hi : Nat) :
    c.intervalOK ns lo hi = true ↔ ∀ k, lo ≤ k → k < hi → c.Fits ns k := by
  induction c generalizing lo hi with
  | done => simp [intervalOK,Fits]
  | call g more ih =>
    simp only [intervalOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih,Fits]
    constructor
    · rintro (empty | ⟨fit,tail⟩) k lower upper
      · omega
      exact ⟨Call.fits_mono fit (by omega),tail k lower upper⟩
    · intro all
      by_cases empty : hi ≤ lo
      · exact .inl empty
      exact .inr ⟨(all (hi-1) (by omega) (by omega)).1,fun k l h => (all k l h).2⟩
  | branch t y z more a b d =>
    simp only [intervalOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,a,b,d,Fits]
    constructor
    · rintro (empty | ⟨⟨yes,no⟩,tail⟩) k lower upper
      · omega
      refine ⟨?_,tail k lower upper⟩
      split
      · exact yes k lower (by omega)
      · exact no k (by omega) upper
    · intro all
      refine .inr ⟨⟨?_,?_⟩,fun k l h => (all k l h).2⟩
      · intro k l h
        simpa only [if_pos (show k < t by omega)] using (all k l (by omega)).1
      · intro k l h
        simpa only [if_neg (show ¬ k < t by omega)] using (all k (by omega) h).1

theorem Shape.safe_iff (q : Shape) : q.Safe ↔ q.intervalOK = true := by
  simp [Safe,intervalOK,Code.interval_iff]

theorem Shape.interval_iff (q : Shape) :
    (q.Safe ∧ q.PostsOK) ↔ (q.intervalOK && decide q.PostsOK) = true := by
  simp [safe_iff]

namespace Controls

private def live : Call := ⟨⟨0,0,2⟩,⟨1,1,3⟩,⟨2,2,4⟩⟩
private def empty : Call := {live with c := ⟨2,2,2⟩}

-- Counters 0 and 1 can reach the first call. The second is reachable
-- exactly when a counter at least 2 can be smaller than the inner guard.
private def huge (outer inner : Nat) (rest : Code := .done) : Shape :=
  ⟨[3,4,5],.straight (2^64-1),.branch outer (.call live .done)
    (.branch inner (.call empty .done) .done .done) rest,[]⟩

theorem intervals :
    (huge 2 2).Bounded ∧ (huge 2 2).form.count = 2^64 ∧
    (huge 2 2).Safe ∧ ¬ (huge 3 2).Safe ∧ ¬ (huge 2 3).Safe ∧
    ¬ (huge 2 2 (.call live .done)).Safe := by
  simp only [Shape.safe_iff]
  decide +kernel

theorem cut_limits :
    (Shape.mk [3,4,5] (.loop 1 2) (.call live .done) []).Safe ∧
    ¬ (Shape.mk [3,4,5] (.loop 1 3) (.call live .done) []).Safe ∧
    ¬ (Shape.mk [3,4,5] (.loop 3 2) (.call live .done) []).Safe ∧
    (Shape.mk [3,4,5] (.recur 0) (.call empty .done) []).Safe := by
  simp only [Shape.safe_iff]
  decide +kernel

end Controls

end Makoto.S1.Forest
