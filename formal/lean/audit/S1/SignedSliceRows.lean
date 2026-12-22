import SignedSliceGoals
import ProjectionRangeProof

/-! Recover facts in the exact order in which they become available.
The result of a call can be any well-typed slice satisfying the helper
contract, even when its other elements differ from the original. -/
namespace Makoto.S1.SignedSlice
open Projection

set_option maxHeartbeats 1800000

variable {q : Shape} {ρ : Env} {x : E .int} {i j : Nat}

theorem eval_literal (n : Int) (ρ : Env) : (literal n).eval ρ 0 = n := by
  cases n <;> rfl

theorem signed_iff : (signed x).eval ρ 0 ↔ SignedScale.Word (x.eval ρ 0) := by
  simp only [signed,E.eval,eval_literal]
  rfl

theorem entry_iff : Holds ρ q.entry ↔ Projection.Array q.n (ρ.lists 0) ∧
    q.Input (ρ.ints 1) (ρ.ints 2) (ρ.ints 3) (ρ.ints 4) := by
  simp only [Shape.entry,bounds,holds_append,holds_cons,holds_nil,array_iff,signed_iff,E.eval,
    eval_literal,Shape.Input,Bounds.Has,and_true]
  grind

theorem bind_iff : Holds ρ (bind i x) ↔
    ρ.ints i = x.eval ρ 0 ∧ SignedScale.Word (ρ.ints i) := by
  simp only [bind,holds_cons,holds_nil,signed_iff,E.eval,and_true]

theorem cast_iff : Holds ρ (castTo i j) ↔ ρ.ints i = ρ.ints j ∧ Word 64 (ρ.ints i) := by
  simp only [castTo,holds_cons,holds_nil,word_iff,E.eval,and_true]

theorem scaled_iff : Holds ρ q.scaled ↔ Holds ρ q.entry ∧
    ρ.ints 5 = ρ.ints 2 * ρ.ints 3 ∧ SignedScale.Word (ρ.ints 5) := by
  rw [Shape.scaled,holds_append,bind_iff]; rfl

theorem low_iff : Holds ρ q.low ↔ Holds ρ q.scaled ∧
    ρ.ints 6 = ρ.ints 1 + ρ.ints 5 ∧ SignedScale.Word (ρ.ints 6) := by
  rw [Shape.low,holds_append,bind_iff]; rfl

theorem high_iff : Holds ρ q.high ↔ Holds ρ q.low ∧
    ρ.ints 7 = ρ.ints 6 + ρ.ints 4 ∧ SignedScale.Word (ρ.ints 7) := by
  rw [Shape.high,holds_append,bind_iff]; rfl

theorem first_iff : Holds ρ q.first ↔ Holds ρ q.high ∧
    ρ.ints 8 = ρ.ints 6 ∧ Word 64 (ρ.ints 8) := by
  rw [Shape.first,holds_append,cast_iff]

theorem both_iff : Holds ρ q.both ↔ Holds ρ q.first ∧
    ρ.ints 9 = ρ.ints 7 ∧ Word 64 (ρ.ints 9) := by
  rw [Shape.both,holds_append,cast_iff]

theorem ready_iff : Holds ρ q.ready ↔ Holds ρ q.both ∧
    (ρ.ints 10 = ρ.ints 8 ∧ Word 64 (ρ.ints 10)) ∧
    (ρ.ints 11 = ρ.ints 9 ∧ Word 64 (ρ.ints 11)) ∧
    ρ.ints 10 ≤ ρ.ints 11 ∧ ρ.ints 11 ≤ (ρ.lists 0).length := by
  simp only [Shape.ready,preRange,holds_append,cast_iff,holds_cons,holds_nil,E.eval,
    Makoto.Seq.len,and_true,and_assoc]

def part (ρ : Env) := V2.list_slice (ρ.lists 0) (ρ.ints 10) (ρ.ints 11)

theorem write_iff : Holds ρ q.write ↔ Holds ρ q.ready ∧ Slice (ρ.lists 12) ∧
    ((ρ.lists 12).length : Int) = (part ρ).length ∧
    ((ρ.lists 12).length : Int) = ρ.ints 11 - ρ.ints 10 ∧
    Makoto.Seq.get (ρ.lists 12) 0 = ↑q.expect ∧
    ρ.lists 13 = V2.list_splice (ρ.lists 0) (ρ.ints 10) (ρ.ints 11) (ρ.lists 12) := by
  simp only [Shape.write,holds_append,holds_cons,holds_nil,slice_iff,window,E.eval,
    Makoto.Seq.len,and_true]
  rfl

def Shape.defined (q : Shape) := q.entry ++
  [E.and (.eq (.len (.bv 5)) (.num q.n)) (elements (.bv 5) (.num q.n)),
   .eq (.len (.bv 5)) (.num q.n)]

structure Conditions (q : Shape) : Prop where
  put : Valid q.helper
  spec : ∀ ρ, Holds ρ q.defined →
    0 ≤ ρ.ints 1 + ρ.ints 2 * ρ.ints 3 ∧
    ρ.ints 1 + ρ.ints 2 * ρ.ints 3 < (ρ.lists 5).length
  mul : ∀ ρ, Holds ρ q.entry → SignedScale.Word (ρ.ints 2 * ρ.ints 3)
  low : ∀ ρ, Holds ρ q.scaled → SignedScale.Word (ρ.ints 1 + ρ.ints 5)
  high : ∀ ρ, Holds ρ q.low → SignedScale.Word (ρ.ints 6 + ρ.ints 4)
  first : ∀ ρ, Holds ρ q.high → Word 64 (ρ.ints 6)
  second : ∀ ρ, Holds ρ q.first → Word 64 (ρ.ints 7)
  order : ∀ ρ, Holds ρ q.both → ρ.ints 8 ≤ ρ.ints 9
  inside : ∀ ρ, Holds ρ q.both → ρ.ints 9 ≤ (ρ.lists 0).length
  call : ∀ ρ, Holds ρ q.ready → (part ρ).length > (0 : Int)
  length : ∀ ρ, Holds ρ q.write → ((ρ.lists 13).length : Int) = ↑q.n
  contents : ∀ ρ, Holds ρ q.write →
    Makoto.Seq.get (ρ.lists 13) (ρ.ints 1 + ρ.ints 2 * ρ.ints 3) = ↑q.expect

theorem conditions : Valid q.goals ↔ Conditions q := by
  have split : ∀ a b, Valid (a ++ b) ↔ Valid a ∧ Valid b := by
    simp [Valid,or_imp,forall_and]
  rw [Shape.goals,split]
  simp only [valid_cons,valid_nil,and_true,Row.valid,spec,row,signed_iff,word_iff,
    product,position,lower,upper,boundRead,window,E.eval,Makoto.Seq.len]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
  intro h
  exact ⟨h.put,h.spec,h.mul,h.low,h.high,h.first,h.second,h.order,h.inside,h.call,h.length,h.contents⟩

end Makoto.S1.SignedSlice
