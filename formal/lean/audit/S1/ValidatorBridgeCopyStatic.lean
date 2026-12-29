import ValidatorBridgeCopyFormation
import ValidatorBridgeLinearityValues

/-! Relate the record-flag rule to the full recursive field check
    in the Raw data checker. The two agree on all bounded types when
    the declaration table passes its Copy premises. -/
namespace Makoto.S1.ValidatorBridge.Linearity.Copy
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

variable {p : Program} {t u : Ty} {n m i j fuel : Nat} {ids : List Nat}
open Raw.Full

theorem taller (proof : Proof p t n) : Proof p t (n+1) := by
  induction proof with
  | stop ok tag => exact .stop ok tag
  | follow ok tag _ ih => exact .follow ok tag ih

theorem change (proof : Proof p t n) (shape : allowed p t = allowed p u)
    (same : inspect t = inspect u) : Proof p u n := by
  cases proof with
  | stop ok tag => exact .stop (shape.symm.trans ok) (same.symm.trans tag)
  | follow ok tag sub => exact .follow (shape.symm.trans ok) (same.symm.trans tag) sub

theorem wrap (copy : check p t = true) (shape : allowed p t = allowed p u)
    (same : inspect t = inspect u) : check p u = true := by
  obtain ⟨_,proof⟩ := check_iff.mp copy
  exact check_iff.mpr ⟨_,change proof shape same⟩

theorem derived (ok : Static.free p true n t = true) : Proof p t n := by
  induction n generalizing t with
  | zero => simp [Static.free] at ok
  | succ n ih =>
    cases t <;> simp only [Static.free] at ok <;> try contradiction
    case Unit | Bool | Int => exact .stop rfl rfl
    case Struct i =>
      split at ok <;> try contradiction
      rename_i d atI
      exact .stop (by simp only [allowed,atI]; exact (Bool.and_eq_true_iff.mp ok).1) rfl
    case Enum i =>
      split at ok <;> try contradiction
      rename_i d atI
      simp only [Bool.and_eq_true,Bool.not_true,Bool.false_or,List.all_eq_true] at ok
      refine .follow (by simp [allowed,atI,ok.1]) (i := i) rfl ?_
      intro u inside
      simp only [row,atI,List.mem_flatten] at inside
      obtain ⟨ts,a,b⟩ := inside
      exact ih (ok.2 ts a u b)
    case Refined i =>
      split at ok <;> try contradiction
      rename_i d atI
      refine .follow (by simp [allowed,atI]) (i := i) rfl ?_
      intro u inside
      simp only [row,atI,List.mem_singleton] at inside
      subst u
      exact ih ok
    all_goals exact taller (change (ih ok) rfl rfl)

theorem admitted (ok : Static.free p true n t = true) : check p t = true :=
  check_iff.mpr ⟨_,derived ok⟩

theorem complete (table : formed p = true) (small : Static.bounded p n t = true)
    (copy : check p t = true) : Static.free p true n t = true := by
  have ok := allowedOf copy
  induction n generalizing t with
  | zero => simp [Static.bounded] at small
  | succ n ih =>
    cases t <;> simp only [Static.bounded] at small <;> try contradiction
    case Unit | Bool | Int => rfl
    case Struct i =>
      split at small <;> try contradiction
      rename_i d atI
      simp only [allowed,atI] at ok
      simp only [List.all_eq_true] at small
      simp only [Static.free,atI,ok,if_true,Bool.true_and,List.all_eq_true]
      intro f member
      have yes := (flags table atI ok).2 f member
      exact ih (small f member) yes (allowedOf yes)
    case Enum i =>
      split at small <;> try contradiction
      rename_i d atI
      simp only [allowed,atI] at ok
      simp only [List.all_eq_true] at small
      simp only [Static.free,atI,ok,Bool.or_true,Bool.true_and,List.all_eq_true]
      intro ts here u inside
      have yes := nested copy (i := i) rfl u (by simp [row,atI]; exact ⟨ts,here,inside⟩)
      exact ih (small ts here u inside) yes (allowedOf yes)
    case Refined i =>
      split at small <;> try contradiction
      rename_i d atI
      simp only [Static.free,atI]
      have yes := nested copy (i := i) rfl d.base (by simp [row,atI])
      exact ih small yes (allowedOf yes)
    all_goals
      simp only [Static.free]
      exact ih small (wrap copy rfl rfl) ok

theorem agrees (table : formed p = true) (small : Static.bounded p n t = true) :
    Static.free p true n t = check p t := by
  rw [Bool.eq_iff_iff]
  exact ⟨admitted,complete table small⟩

#print axioms agrees
end Makoto.S1.ValidatorBridge.Linearity.Copy
