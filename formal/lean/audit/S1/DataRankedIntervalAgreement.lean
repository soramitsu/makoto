import DataRankedIntervalModel

/-! On ordered integer endpoints the recurrence reaches the specified
    initial value. The two helper layers are uniquely determined, so
    the result is independent of all backward trajectories. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked
open Schema
open FiniteChain (Args Link)
open Digits (arg)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {p : Program} {M N : Meaning}

theorem Helpers.forced (sat : Follows p M) :
    Same M (Helpers.model p) (Helpers.known p) := by
  have earlier : Same M (Helpers.first p) (Helpers.leaf p) := by
    intro i take
    obtain ⟨f,hit,_⟩ := (Option.any_eq_true ..).mp take
    have eq := fun xs => Helpers.firstEval take hit M xs
    exact ⟨funext fun xs => (sat _ _ xs hit).1.trans (eq xs),
      funext fun xs => propext ((sat _ _ xs hit).2.trans (iff_of_eq (congrArg Image.yes (eq xs))))⟩
  intro i take
  rcases Bool.or_eq_true_iff.mp take with l | h
  · obtain ⟨a,b⟩ := earlier i l
    obtain ⟨c,d⟩ := Helpers.firstAgrees p i l
    exact ⟨a.trans c.symm,b.trans d.symm⟩
  obtain ⟨f,hit,row⟩ := (Option.any_eq_true ..).mp h
  have eq (xs : Args) : @mean M p (.given f xs) f.body =
      Helpers.eval p (Helpers.first p) i xs := by
    rw [Helpers.eval,hit]
    exact earlier.mean f.body _ (Bool.and_eq_true_iff.mp row).2
  exact ⟨funext fun xs => (sat _ _ xs hit).1.trans (eq xs),
    funext fun xs => propext ((sat _ _ xs hit).2.trans (iff_of_eq (congrArg Image.yes (eq xs))))⟩

namespace Interval
variable {f : SpecFn} {i : Nat} {c : Code}

theorem position (c : Code) (xs : Args) (i : Int) :
    arg (c.put xs i) (c.key-1) = arg xs (c.key-1) ∧ arg (c.put xs i) c.key = .int i := by
  unfold Code.key Code.put
  split <;> exact ⟨rfl,rfl⟩

theorem agree (hit : p.specFns[i]? = some f) (ok : read p i f = some c)
    (left : Follows p M) (right : Follows p N)
    (xs : Args) (start : Int) (n : Nat)
    (lo : arg xs (c.key-1) = .int start) (hi : arg xs c.key = .int (start+n)) :
    @Meaning.value M i xs = @Meaning.value N i xs := by
  have eq (T : Meaning) (all : Follows p T) (ys : Args) :=
    (all i f ys hit).1.trans (equation ok (Helpers.forced all) ys)
  induction n generalizing xs with
  | zero =>
    rw [eq M left,eq N right]
    simp [Link.body,link,combine,hi,lo]
  | succ n ih =>
    have before : (arg xs c.key).num - 1 = start+n := by rw [hi,Image.numInt]; omega
    have more := ih (c.put xs (start+n)) ((position c xs _).1.trans lo) (position c xs _).2
    rw [eq M left,eq N right]
    simp only [Link.body,link,before,more]

#print axioms Helpers.forced
#print axioms position
#print axioms agree
end Interval
end Makoto.S1.Raw.Full.Goal.Ranked
