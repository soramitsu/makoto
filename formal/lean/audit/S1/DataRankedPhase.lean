import DataRankedScan

/-! In a mutual recursion a call may pass the measured argument to
    another declaration unchanged. Such a call must move to a strictly
    earlier phase. The next strict decrease can reset the phase. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.Phase
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Schedule where
  plan : Plan
  phase : Nat → Nat

/-- The number of declarations bounds the number of distinct
    phases needed within a group. Compare the bounded values. -/
def phase (p : Program) (u : Schedule) (i : Nat) := min p.specFns.length (u.phase i)

def order (p : Program) (u : Schedule) : Order :=
  ⟨u.plan.level,fun i xs =>
    (u.plan.rank p).measure i xs * (p.specFns.length + 1) + phase p u i⟩

def passing (key : Nat) : Spec → Bool
  | ⟨.Local i,_,_⟩ => i == key
  | ⟨.SeqLen ⟨.Local i,_,_⟩,_,_⟩ => i == key
  | _ => false

def forward (p : Program) (u : Schedule) (i j : Nat) (args : List Spec) : Bool :=
  u.plan.level j == u.plan.level i && decide (phase p u j < phase p u i) &&
    (p.specFns[j]?).any fun g =>
      ((g.params.zip args).lookup (u.plan.key j)).any (passing (u.plan.key i))

variable {p : Program} {u : Schedule} {M N : Meaning} {i j key : Nat} {xs ys : List Image}
    {v : View} {facts : Facts} {args : List Spec} {e : Spec}

theorem strict (lt : Earlier p (u.plan.rank p) j ys i xs) :
    Earlier p (order p u) j ys i xs := by
  rcases lt with ⟨inside,low | ⟨level,small⟩⟩
  · exact ⟨inside,.inl low⟩
  refine ⟨inside,.inr ⟨level,?_⟩⟩
  have scale := Nat.mul_le_mul_right (p.specFns.length+1) small
  rw [Nat.succ_mul] at scale
  have bound : phase p u j ≤ p.specFns.length := Nat.min_le_left _ _
  simp only [order]
  omega

theorem restrict (h : Agree p (order p u) M N i xs) : Agree p (u.plan.rank p) M N i xs :=
  fun _ _ lt => h _ _ (strict lt)

theorem passed (ok : passing key e = true) :
    size (@mean M p v e) ≤ size (v.cur key) := by
  unfold passing at ok
  split at ok <;> try contradiction
  · rw [← eq_of_beq ok]
    exact Nat.le_refl _
  rw [← eq_of_beq ok]
  simp [mean,size,Image.int,Image.num]
  exact Nat.le_max_right _ _

theorem preceding (scope : Scope p u.plan i xs facts v) (ok : forward p u i j args = true) :
    Earlier p (order p u) j (@means M p v args) i xs := by
  simp only [forward,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Option.any_eq_true] at ok
  obtain ⟨⟨level,low⟩,g,callee,a,found,pass⟩ := ok
  refine ⟨(List.getElem?_eq_some_iff.mp callee).choose,.inr ⟨level,?_⟩⟩
  have small : (u.plan.rank p).measure j (@means M p v args) ≤ (u.plan.rank p).measure i xs := by
    rw [scope.ranked]
    simp only [Plan.rank,callee,View.given,Ranked.lookup _ found,Option.getD_some]
    exact passed pass
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ small) low

theorem forwarded (h : Agree p (order p u) M N i xs)
    (scope : Scope p u.plan i xs facts v) (inside : scanArgs p u.plan i facts args = true)
    (ok : forward p u i j args = true) (ty : Ty) (span : Span) :
    @mean M p v ⟨.Call j args,ty,span⟩ = @mean N p v ⟨.Call j args,ty,span⟩ := by
  have smaller := h _ _ (preceding (M := N) scope ok)
  simp only [mean,(restrict h).args args scope inside,smaller.1,smaller.2]

#print axioms strict
#print axioms restrict
#print axioms passed
#print axioms preceding
#print axioms forwarded
end Makoto.S1.Raw.Full.Goal.Ranked.Phase
