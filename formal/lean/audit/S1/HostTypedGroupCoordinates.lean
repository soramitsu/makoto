import HostTypedGroupScope
import DataRankedPhase

/-! Match the caller and callee coordinates in order. The callee may
    use a different parameter layout. Missing trailing callee entries
    contribute zero. Either a component strictly decreases, or all
    transmitted components are nonincreasing and the phase decreases. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g : SpecFn} {xs ys : List Image}
    {i j key n : Nat} {M N : Meaning} {v w : View}
    {e a b : Spec} {es : List Spec} {keys : List Nat}
variable {u : Scheme} {s : State} {f : SpecFn}
variable {ks js : List Nat} {current prior : Nat}

def compare (g : SpecFn) (args : List Spec) (s : State) (done : Bool) :
    List Nat → List Nat → Bool
  | [],[] => done
  | [],_::_ => false
  | k::ks,[] => (s k).armed || compare g args s done ks []
  | k::ks,j::js => ((g.params.zip args).lookup j).any fun arg =>
    ((s k).armed && lowers k (s k).small arg) ||
      (Phase.passing k arg && compare g args s done ks js)

theorem finish (n : Nat) (lt : prior < current) : Smaller n ([],prior) ([],current) := by
  induction n with
  | zero => exact lt
  | succ _ ih => exact Or.inr ⟨rfl,ih⟩

theorem onward {x y : Tuple} (le : x.1.headD 0 ≤ y.1.headD 0)
    (tail : Smaller n (next x) (next y)) : Smaller (n+1) x y :=
  (Nat.lt_or_eq_of_le le).elim Or.inl (fun eq => Or.inr ⟨eq,tail⟩)

theorem compares (scope : Scope p i xs s v) (room : ks.length ≤ n)
    (ok : compare g es s (decide (prior < current)) ks js = true) :
    Smaller n (counts (.given g (@means M p v es)) js,prior) (counts v ks,current) := by
  induction ks generalizing n js with
  | nil =>
    cases js with
    | nil => exact finish n (of_decide_eq_true ok)
    | cons => contradiction
  | cons k ks ih =>
    cases n with
    | zero => simp at room
    | succ n =>
      have tail := Nat.le_of_succ_le_succ room
      cases js with
      | nil =>
        rcases Bool.or_eq_true_iff.mp ok with on|rest
        · exact Or.inl (scope.pos _ on)
        exact onward (Nat.zero_le _) (ih tail rest)
      | cons j js =>
        obtain ⟨a,found,step⟩ := (Option.any_eq_true ..).mp ok
        have same : (View.given g (@means M p v es)).cur j = @mean M p v a := by
          simp only [View.given,Ranked.lookup _ found,Option.getD_some]
        have head : (counts (.given g (@means M p v es)) (j::js)).headD 0 =
            size (@mean M p v a) := congrArg size same
        simp only [Bool.or_eq_true,Bool.and_eq_true] at step
        rcases step with ⟨on,strict⟩ | ⟨pass,rest⟩
        · exact Or.inl (head.symm ▸ lowered strict (scope.pos _ on) (scope.limits _))
        apply onward _ (ih tail rest)
        exact head.symm ▸ Phase.passed pass

#print axioms finish
#print axioms onward
#print axioms compares
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups
