import DataCallExtend
import DataGoalExtend
import DataGoalLevel
import DataGoalRule

/-! Check a set of mutually dependent bodies in their original slots.
    Keep bodyless declarations. A hidden body loses its intrinsic
    label too, so hiding code cannot manufacture a builtin. -/
namespace Makoto.S1.Raw.Full.Goal.Subset
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000

def mask (keep : Nat → Bool) (f : Func) (i : Nat) : Func :=
  if keep i || f.body.isNone then f else {f with body := none, intrinsic := none}

def program (p : Program) (keep : Nat → Bool) : Program :=
  {p with fns := p.fns.zipIdx.map fun (f,i) => mask keep f i}

def check (p : Program) (keep : Nat → Bool) : Bool :=
  let q := program p keep
  wide p == wide q && Calls.accepts handed q && layered q &&
    q.fns.all fun f => f.body.isNone || equalRows p q f

variable {p : Program} {keep : Nat → Bool} {i : Nat} {f : Func} {code : Block}

theorem slot (p : Program) (keep : Nat → Bool) (i : Nat) :
    (program p keep).fns[i]? = (p.fns[i]?).map fun g => mask keep g i := by
  simp only [program,List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add]
  cases p.fns[i]? <;> rfl

theorem extension (p : Program) (keep : Nat → Bool) : Calls.Extend.Agrees (program p keep) p := by
  refine ⟨rfl,rfl,?_⟩
  intro j
  rw [slot]
  cases atSlot : p.fns[j]? with
  | none => exact .inl rfl
  | some g =>
    by_cases present : keep j || g.body.isNone
    · exact .inl (by simp only [Option.map_some,mask,if_pos present])
    · exact .inr ⟨g,rfl,by simp only [Option.map_some,mask,if_neg present]⟩

theorem kept (atSlot : p.fns[i]? = some f) (yes : keep i = true) :
    (program p keep).fns[i]? = some f := by simp [slot,atSlot,mask,yes]

theorem original (atSlot : (program p keep).fns[i]? = some f) (active : f.body.isSome = true) :
    p.fns[i]? = some f ∧ keep i = true := by
  rw [slot] at atSlot
  obtain ⟨g,orig,rfl⟩ := Option.map_eq_some_iff.mp atSlot
  cases flag : keep i <;> cases b : g.body <;> simp [mask,flag,b,orig] at active ⊢

theorem same (ok : check p keep = true) (atSlot : (program p keep).fns[i]? = some f)
    (active : f.body.isSome = true) :
    ∃ gs, goals p f = some gs ∧ goals (program p keep) f = some gs := by
  have both := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 f (List.mem_of_getElem? atSlot)
  have eq : equalRows p (program p keep) f = true := by
    rcases Bool.or_eq_true_iff.mp both with h|h
    · simp [Option.isNone_iff_eq_none.mp h] at active
    · exact h
  exact equalRows.sound eq

end Makoto.S1.Raw.Full.Goal.Subset
