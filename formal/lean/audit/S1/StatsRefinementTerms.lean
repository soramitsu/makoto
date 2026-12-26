import StatsRefinement
import DataGoalModel

/-! Connect an order refinement to ordinary record projections and updates
    in the goal language. The binder uses the base structure as its carrier.
    Its range and order are separate propositions. -/
namespace Makoto.S1.Raw.Full.StatsRefinement
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 2000000

def invariant (l : Layout) (t : Term) : Term :=
  .le (.field l.base 1 t) (.field l.base 0 t)

def bounds (l : Layout) (t : Term) : Term :=
  .both [(.field l.base 0 t : Term).range l.word, (.field l.base 1 t : Term).range l.word]

def condition (l : Layout) (t : Term) : Term :=
  .both [bounds l t,invariant l t]

variable {p : Program} {i : Nat} {l : Layout} {r s x : Int} {v : Value} {t u : Term}

theorem baseCondition (ok : recognize p i = some l) :
    Goal.condition p (.Struct l.base) t = some (bounds l t) := by
  obtain ⟨_,⟨_,_,_,dd,fs⟩,_⟩ := declared ok
  simp [Goal.condition,conds,dd,fs,bounds,List.zipIdx]

variable [Meaning] {ρ : Valuation}

theorem seenPair {d : Image} (seen : Sees d (value l r s)) :
    d = .node .record [.int r,.int s] := by
  have live : (value l r s).live = true := by simp [value,number,Value.live,Value.every,filled]
  rw [seesImage seen live]
  simp [value,number,image,label]

theorem invariant_iff (seen : Sees (t.val p ρ) (value l r s)) :
    (invariant l t).holds p ρ ↔ s ≤ r := by
  simp [invariant,seenPair seen]

theorem condition_iff (ok : recognize p i = some l)
    (seen : Sees (t.val p ρ) (value l r s)) :
    (condition l t).holds p ρ ↔ Valid p i (value l r s) := by
  rw [pair_iff ok]
  simp [condition,bounds,bothHolds,rangeHolds,invariant_iff seen,seenPair seen,and_assoc]

/-- A precise introduction rule for a complete value, using the new
    proposition as an obligation. Only the structural type is required. -/
theorem introduce_iff (ok : recognize p i = some l)
    (typed : Static.Has p false (.Struct l.base) v) (seen : Sees (t.val p ρ) v) :
    (invariant l t).holds p ρ ↔ Valid p i v := by
  have h : Static.Has p false (.Refined i) v := by
    rw [← Static.stripHas (n := 64),(carrier ok).2]
    exact typed
  obtain ⟨r,s,rfl,rn,sn⟩ := (typed_iff ok).mp h
  simp [invariant_iff seen,pair_iff ok,rn,sn]


theorem seenValue (l : Layout) (r s : Int) :
    Sees (.node .record [.int r,.int s]) (value l r s) := by
  refine .node rfl rfl ?_
  intro j d v someD someV
  match j with
  | 0 | 1 => cases someD; cases someV; exact scalar rfl
  | j+2 => simp at someV

/-- Universal quantification over the base record with the guard is
    exact. In particular the order part of the guard cannot be obtained
    from the base carrier alone. -/
theorem realized_iff (ok : recognize p i = some l)
    (fit : Fit p false (.Struct l.base) (t.val p ρ)) :
    (condition l t).holds p ρ ↔ ∃ v, Valid p i v ∧ Sees (t.val p ρ) v := by
  constructor
  · intro holds
    obtain ⟨_,⟨d,a,b,dd,fs⟩,_⟩ := declared ok
    have shape : ∀ {z}, Fit p false (.Struct l.base) z → ∃ r s, z = .node .record [.int r,.int s] := by
      intro z typed
      cases typed with
      | @record _ d' xs found len fields =>
        rw [dd] at found
        cases found
        rw [fs] at len fields
        match xs with
        | [x,y] =>
          have left := fields 0 x ⟨a,.Int l.word⟩ rfl rfl
          have right := fields 1 y ⟨b,.Int l.word⟩ rfl rfl
          cases left; cases right; exact ⟨_,_,rfl⟩
        | [] | [_] | _::_::_::_ => simp at len
    obtain ⟨r,s,eq⟩ := shape fit
    have seen : Sees (t.val p ρ) (value l r s) := eq.symm ▸ seenValue l r s
    exact ⟨_,(condition_iff ok seen).mp holds,seen⟩
  · rintro ⟨v,valid,seen⟩
    obtain ⟨r,s,rfl,_⟩ := (valid_iff ok).mp valid
    exact (condition_iff ok seen).mpr valid

theorem updatedReceived (root : Sees (t.val p ρ) (value l r s))
    (rhs : Sees (u.val p ρ) (number x l.word)) :
    Sees ((Term.update l.base 0 t u).val p ρ) (value l x s) := by
  rw [Term.valUpdate,seenPair root,seesNumber rhs]
  exact seenValue ..

theorem updatedSent (root : Sees (t.val p ρ) (value l r s))
    (rhs : Sees (u.val p ρ) (number x l.word)) :
    Sees ((Term.update l.base 1 t u).val p ρ) (value l r x) := by
  rw [Term.valUpdate,seenPair root,seesNumber rhs]
  exact seenValue ..

end Makoto.S1.Raw.Full.StatsRefinement
