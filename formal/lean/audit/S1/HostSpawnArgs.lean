import HostSpawn
import SharedValues
import ThreadQuestions

/-! Translate each original argument to the frame operand evaluator.
    Success preserves the relation on every surviving slot. Moves
    clear both stores even if a later spawn is refused. -/
namespace Makoto.S1.HostSpawn.Decoded
open Raw.Full.Goal SharedCells
set_option autoImplicit false
set_option maxHeartbeats 3000000

def scalar : Schema.IntTy → Ty
  | .U8 => .u8
  | .U16 => .u16
  | .U32 => .u32
  | .U64 => .u64
  | .U128 => .u128
  | .Usize => .usize
  | .I8 => .i8
  | .I16 => .i16
  | .I32 => .i32
  | .I64 => .i64
  | .I128 => .i128

def translate : Schema.Operand → Option S1.Operand
  | .Move i => some (.move i)
  | .Copy i => some (.copy i)
  | .Const (.Int s t) => do
    let n ← s.toInt?
    guard ((scalar t).Fits n)
    return .const (.num (scalar t) n)
  | _ => none

def translateAll : List Schema.Operand → Option (List S1.Operand)
  | [] => some []
  | a::args => return (← translate a)::(← translateAll args)

abbrev Relation := Option Value → Option Term → Prop
def relates (R : Relation) (s : Frame) (σ : Sym) := ∀ i, R (s i) (σ.at i)

variable {R : Relation} {s t : Frame} {σ : Sym}

theorem clear (nil : R none none) (start : relates R s σ) (i : Nat) :
    relates R (setSlot s i none) {σ with cur := σ.cur.set i none} := by
  intro j
  by_cases eq : j = i
  · subst j
    by_cases inside : i < σ.cur.length
    · simpa [setSlot,Sym.at,inside] using nil
    · simpa [setSlot,Sym.at,List.getElem?_eq_none (by simpa using Nat.le_of_not_gt inside :
        (σ.cur.set i none).length ≤ i)] using nil
  · simpa [setSlot,Sym.at,eq,List.getElem?_set_ne (Ne.symm eq)] using start j

theorem residual {args : List Schema.Operand} {os : List S1.Operand} {xs : List Value}
    (nil : R none none) (start : relates R s σ) (read : translateAll args = some os)
    (eval : S1.operands s os = some (xs,t)) : relates R t (σ.moved args) := by
  induction args generalizing s σ os xs with
  | nil =>
    simp only [translateAll,Option.some.injEq] at read
    subst os
    simp only [S1.operands,Option.some.injEq,Prod.mk.injEq] at eval
    rw [← eval.2]
    exact start
  | cons a args ih =>
    simp only [translateAll,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at read
    obtain ⟨o,first,rest,next,rfl⟩ := read
    simp only [S1.operands,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at eval
    obtain ⟨⟨v,u⟩,one,⟨vs,w⟩,more,pair⟩ := eval
    obtain ⟨_,rfl⟩ := Prod.mk.inj pair
    cases a with
    | Move i =>
      simp only [translate,Option.some.injEq] at first
      subst o
      have h := S1.move_consumes one
      have same : u = setSlot s i none := by
        funext j
        by_cases is : j = i
        · subst j; simpa only [setSlot,if_true] using h.1
        · rw [slot_frame _ _ is]; exact h.2 j is
      subst u
      exact ih (clear nil start i) next more
    | Copy i =>
      simp only [translate,Option.some.injEq] at first
      subst o
      simp only [S1.operand,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at one
      obtain ⟨_,_,_,rfl⟩ := one
      exact ih start next more
    | Const c =>
      unfold translate at first
      split at first <;> try contradiction
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at first
      obtain ⟨_,_,_,_,rfl⟩ := first
      rw [S1.operand] at one
      split at one <;> try contradiction
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj one)
      exact ih start next more

end Makoto.S1.HostSpawn.Decoded
