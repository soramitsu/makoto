import DualSliceGoals
import SignedSliceValid

/-! Name the propositions of the original caller and helper rows.
Each binder equality refers to the actual operands of that endpoint. -/
namespace Makoto.S1.DualSlice
open Projection
open SignedSlice (bounds Bounds product position castTo spec boundRead
  bind_iff cast_iff signed_iff eval_literal)
set_option maxHeartbeats 1800000

variable {q : Shape} {ρ : Env}

def args (ρ : Env) (p : Int → Int → Int → Int → Int → Int → Prop) :=
  p (ρ.ints 1) (ρ.ints 2) (ρ.ints 3) (ρ.ints 4) (ρ.ints 5) (ρ.ints 6)

theorem entry_iff : Holds ρ q.entry ↔ Projection.Array q.n (ρ.lists 0) ∧ args ρ q.Input := by
  simp only [Shape.entry,bounds,holds_append,holds_cons,holds_nil,array_iff,signed_iff,E.eval,
    eval_literal,args,Shape.Input,Bounds.Has,and_true]
  grind

theorem scaled_iff : Holds ρ q.scaled ↔ Holds ρ q.entry ∧
    ρ.ints 7 = ρ.ints 2 * ρ.ints 3 ∧ SignedScale.Word (ρ.ints 7) := by
  rw [Shape.scaled,holds_append,bind_iff]; rfl

theorem low_iff : Holds ρ q.low ↔ Holds ρ q.scaled ∧
    ρ.ints 8 = ρ.ints 1 + ρ.ints 7 ∧ SignedScale.Word (ρ.ints 8) := by
  rw [Shape.low,holds_append,bind_iff]; rfl

theorem extended_iff : Holds ρ q.extended ↔ Holds ρ q.low ∧
    ρ.ints 9 = ρ.ints 5 * ρ.ints 6 ∧ SignedScale.Word (ρ.ints 9) := by
  rw [Shape.extended,holds_append,bind_iff]; rfl

theorem high_iff : Holds ρ q.high ↔ Holds ρ q.extended ∧
    ρ.ints 10 = ρ.ints 4 + ρ.ints 9 ∧ SignedScale.Word (ρ.ints 10) := by
  rw [Shape.high,holds_append,bind_iff]; rfl

theorem first_iff : Holds ρ q.first ↔ Holds ρ q.high ∧
    ρ.ints 11 = ρ.ints 8 ∧ Word 64 (ρ.ints 11) := by
  rw [Shape.first,holds_append,cast_iff]

theorem both_iff : Holds ρ q.both ↔ Holds ρ q.first ∧
    ρ.ints 12 = ρ.ints 10 ∧ Word 64 (ρ.ints 12) := by
  rw [Shape.both,holds_append,cast_iff]

theorem ready_iff : Holds ρ q.ready ↔ Holds ρ q.both ∧
    (ρ.ints 13 = ρ.ints 11 ∧ Word 64 (ρ.ints 13)) ∧
    (ρ.ints 14 = ρ.ints 12 ∧ Word 64 (ρ.ints 14)) ∧
    ρ.ints 13 ≤ ρ.ints 14 ∧ ρ.ints 14 ≤ (ρ.lists 0).length := by
  simp only [Shape.ready,preRange,holds_append,cast_iff,holds_cons,holds_nil,E.eval,
    Makoto.Seq.len,and_true,and_assoc]

def part (ρ : Env) := V2.list_slice (ρ.lists 0) (ρ.ints 13) (ρ.ints 14)

theorem write_iff : Holds ρ q.write ↔ Holds ρ q.ready ∧ Slice (ρ.lists 15) ∧
    ((ρ.lists 15).length : Int) = (part ρ).length ∧
    ((ρ.lists 15).length : Int) = ρ.ints 14 - ρ.ints 13 ∧
    Makoto.Seq.get (ρ.lists 15) 0 = ↑q.expect ∧
    ρ.lists 16 = V2.list_splice (ρ.lists 0) (ρ.ints 13) (ρ.ints 14) (ρ.lists 15) := by
  simp only [Shape.write,holds_append,holds_cons,holds_nil,slice_iff,window,E.eval,
    Makoto.Seq.len,and_true]
  rfl

structure Conditions (q : Shape) : Prop where
  put : Valid q.single.helper
  spec : ∀ ρ, Holds ρ q.defined →
    0 ≤ ρ.ints 1 + ρ.ints 2 * ρ.ints 3 ∧
    ρ.ints 1 + ρ.ints 2 * ρ.ints 3 < (ρ.lists 7).length
  mul : ∀ ρ, Holds ρ q.entry → SignedScale.Word (ρ.ints 2 * ρ.ints 3)
  low : ∀ ρ, Holds ρ q.scaled → SignedScale.Word (ρ.ints 1 + ρ.ints 7)
  mul' : ∀ ρ, Holds ρ q.low → SignedScale.Word (ρ.ints 5 * ρ.ints 6)
  high : ∀ ρ, Holds ρ q.extended → SignedScale.Word (ρ.ints 4 + ρ.ints 9)
  first : ∀ ρ, Holds ρ q.high → Word 64 (ρ.ints 8)
  second : ∀ ρ, Holds ρ q.first → Word 64 (ρ.ints 10)
  order : ∀ ρ, Holds ρ q.both → ρ.ints 11 ≤ ρ.ints 12
  inside : ∀ ρ, Holds ρ q.both → ρ.ints 12 ≤ (ρ.lists 0).length
  call : ∀ ρ, Holds ρ q.ready → (part ρ).length > (0 : Int)
  length : ∀ ρ, Holds ρ q.write → ((ρ.lists 16).length : Int) = ↑q.n
  contents : ∀ ρ, Holds ρ q.write →
    Makoto.Seq.get (ρ.lists 16) (ρ.ints 1 + ρ.ints 2 * ρ.ints 3) = ↑q.expect

theorem conditions : Valid q.goals ↔ Conditions q := by
  have split : ∀ a b, Valid (a ++ b) ↔ Valid a ∧ Valid b := by
    simp [Valid,or_imp,forall_and]
  rw [Shape.goals,split]
  simp only [valid_cons,valid_nil,and_true,Row.valid,spec,row,signed_iff,word_iff,
    product,position,lower,extent,upper,boundRead,window,E.eval,Makoto.Seq.len]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩
  intro h
  exact ⟨h.put,h.spec,h.mul,h.low,h.mul',h.high,h.first,h.second,h.order,h.inside,h.call,
    h.length,h.contents⟩

end Makoto.S1.DualSlice
