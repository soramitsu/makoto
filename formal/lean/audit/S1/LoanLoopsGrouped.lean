import LoanLoopsLogic

/-! Grouping preserves the stronger conditions, including ranks. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
open Control Steps Contracts
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

variable {l : Layout} {q : Goal}

theorem loop_single (a : Loop.Op) (t : Code) : condition l (prepend a t) q = atom l a (condition l t q) := by
  unfold prepend
  split <;> rfl

theorem loop_combine (a b : Code) : condition l (.seq a b) q = condition l a (chain q (condition l b q)) := rfl

theorem loop_branch {a b c d : Code} (i : Nat) (h : condition l a q = condition l b q)
    (k : condition l c q = condition l d q) : condition l (.branch i a c) q = condition l (.branch i b d) q := by
  funext s
  simp only [condition,h,k]

theorem loop_rearrange (l : Layout) (f : Fragment) (i : Nat) (t : Code) (q : Goal) :
    condition l (lower f i t) q = condition l (treeAt f i) (chain q (condition l t q)) := by
  induction f generalizing i t q with
  | skip | innerLoop | resume => rfl
  | dispatch => exact loop_single _ _
  | seq a b ha hb =>
    simp only [lower,treeAt,loop_combine,ha,hb,compose]
  | choose a b ha hb =>
    have done (g : Goal) : chain g (condition l .skip g) = g := same g
    simp only [lower,treeAt,loop_single,loop_combine]
    apply congrArg (atom l (.positive i 2))
    apply loop_branch
    · rw [ha,done]
    · rw [hb,done]

theorem loop_group (l : Layout) (tail : Code) (q : Goal) :
    condition l (updated tail) q = condition l (.seq (.run Loop.code.body) tail) q := by
  simp only [updated,loop_single]
  rfl

theorem loop_inside (l : Layout) {a b : Code} (h : condition l a = condition l b) :
    condition l (context a) = condition l (context b) := by
  funext q s
  simp only [context,condition,h]

theorem loop_normalized (l : Layout) (f : Fragment) :
    condition l (counter f) = condition l (sequence (treeAt f 7)) := by
  apply loop_inside
  funext q
  rw [loop_group,loop_combine,loop_combine,loop_rearrange,loop_combine]

#print axioms loop_normalized
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
