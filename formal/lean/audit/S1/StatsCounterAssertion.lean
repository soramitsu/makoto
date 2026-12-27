import StatsCounterLoan

/-! Interpret the two equalities of a counter assertion on the value
    returned to the caller. Both decimal and machine-maximum literals
    use the actual declared width. -/
namespace Makoto.S1.Raw.Full.Goal.Package.Counter
open Schema
open StatsRefinement (Layout maximum)
set_option autoImplicit false
set_option maxHeartbeats 6000000

def literal (l : Layout) : Spec → Option Int
  | ⟨.Int s,.Int t,_⟩ => if t = l.word then StatsConstructor.literal t s else none
  | ⟨.IntMax t,.Int u,_⟩ => if t = l.word ∧ u = l.word then some (high t) else none
  | _ => none

def expected (l : Layout) (i k j : Nat) : Spec → Option Int
  | ⟨.Binary .Eq ⟨.Field ⟨.Local a,.Refined b,_⟩ n,.Int t,_⟩ v,.Bool,_⟩ =>
    if a = k ∧ b = i ∧ n = j ∧ t = l.word then literal l v else none
  | _ => none

def assertion (l : Layout) (i k : Nat) : Spec → Option (Int × Int)
  | ⟨.Binary .And a b,.Bool,_⟩ => do return (← expected l i k 0 a,← expected l i k 1 b)
  | _ => none

variable [Meaning] {p : Program} {i j k : Nat} {l : Layout} {w : View} {e : Spec} {a b x y : Int}

private theorem readLiteral (ok : literal l e = some a) : mean p w e = .int a := by
  unfold literal at ok
  split at ok <;> try contradiction
  · split at ok <;> try contradiction
    simp [mean,(StatsConstructor.literal_ok ok).1]
  · split at ok <;> try contradiction
    cases ok
    rw [mean]

private theorem equality (ok : expected l i k j e = some a)
    (atSlot : (w.cur k).children[j]? = some (.int x)) :
    (mean p w e).yes ↔ x = a := by
  unfold expected at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i valid
  obtain ⟨rfl,_,rfl,_⟩ := valid
  rw [mean,readLiteral ok]
  simp [mean,meanBinary,judgedYes,isBool,Static.strip,atSlot]

theorem assertion_iff (ok : assertion l i k e = some (a,b))
    (atSlot : w.cur k = image (StatsRefinement.value l x y)) :
    (mean p w e).yes ↔ x = a ∧ y = b := by
  unfold assertion at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,left,_,right,rfl,rfl⟩ := ok
  have pair : w.cur k = .node .record [.int x,.int y] := by
    rw [atSlot]
    simp [StatsRefinement.value,number,image,label]
  rw [mean,meanBinary,judgedYes]
  exact and_congr (equality left (by rw [pair]; rfl)) (equality right (by rw [pair]; rfl))

end Makoto.S1.Raw.Full.Goal.Package.Counter
