import HostTypedLexMeaning

/-! Locate each selected local in the callee parameter list. The
    changed component must shrink under a guard on the actual path.
    Every more significant local must pass through unchanged. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g : SpecFn} {xs ys : List Image}
    {i j key n : Nat} {M N : Meaning} {v w : View}
    {e a b : Spec} {es : List Spec} {keys : List Nat}

abbrev Evidence := Nat → Bool

def Armed (s : Evidence) (v : View) := ∀ k, s k = true → 0 < size (v.cur k)

def branch (s : Evidence) (e : Spec) (yes : Bool) : Evidence :=
  fun k => s k || guarded k yes e

def keep (k : Nat) : Spec → Bool
  | ⟨.Local j,_,_⟩ => k == j
  | _ => false

def drops (g : SpecFn) (args : List Spec) (s : Evidence) : List Nat → Bool
  | [] => false
  | k::ks => ((g.params.zip args).lookup k).any fun arg =>
    (s k && decrement k arg) || (keep k arg && drops g args s ks)

def target (i : Nat) (g : SpecFn) (s : Evidence) (j : Nat) (args : List Spec) : Bool :=
  decide (j < i) ||
    (j == i && g.recursive && decide (args.length = g.params.length) && drops g args s (positions g))

variable {s : Evidence} {yes : Bool}

theorem underGuard (armed : Armed s v) (test : (@mean M p v e).yes ↔ yes = true) :
    Armed (branch s e yes) v :=
  fun k h => positive h (armed k) test

theorem kept (ok : keep key e = true) : @mean M p v e = v.cur key := by
  unfold keep at ok
  split at ok <;> try contradiction
  rw [mean,eq_of_beq ok]

theorem lower (armed : Armed s v) (ok : drops g es s keys = true) :
    Smaller keys (.given g (@means M p v es)) v := by
  induction keys with
  | nil => contradiction
  | cons k ks ih =>
    obtain ⟨arg,found,usable⟩ := (Option.any_eq_true ..).mp ok
    rw [Smaller]
    have value : (View.given g (@means M p v es)).cur k = @mean M p v arg := by
      simp only [View.given,lookup _ found,Option.getD_some]
    rw [value]
    simp only [Bool.or_eq_true,Bool.and_eq_true] at usable
    rcases usable with ⟨guarded,dec⟩|⟨pass,rest⟩
    · exact .inl (decreases dec (armed k guarded))
    exact .inr ⟨congrArg size (kept pass),ih rest⟩

theorem earlier (idx : p.specFns[i]? = some g)
    (armed : Armed s (.given g xs)) (hit : target i g s j es = true) :
    Less p (j,@means M p (.given g xs) es) (i,xs) := by
  simp only [target,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
  rcases hit with before|⟨⟨⟨same,_⟩,_⟩,dec⟩
  · exact .inl before
  exact .inr ⟨same,g,idx,lower armed dec⟩

#print axioms underGuard
#print axioms lower
#print axioms earlier
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank
