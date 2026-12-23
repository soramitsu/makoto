import WovenRows

/-! Invariant entry uses the original seed. Preservation, decrease
and subtraction safety follow at either cut before considering calls. -/
namespace Makoto.S1.Woven
open Projection
open Cross (Vars Facts)
open Forest (Lengths)
open SignedSlice (signed_iff eval_literal)
open Dispatch (Cut seed)

variable {q : Shape} {vs : Vars} {hs : Facts} {ρ : Env}

theorem entry_iff : Holds ρ q.entry ↔
    Forest.Arrays ρ q.sizes 0 ∧ Word 64 (ρ.ints q.n) ∧ Word 8 (ρ.ints (q.n+1)) ∧
    Word 64 (ρ.ints (q.n+2)) ∧ SignedScale.Word (ρ.ints (q.n+3)) ∧
    ρ.ints q.n ≤ ↑q.u ∧ ρ.ints (q.n+2) ≤ ↑q.v ∧
    q.low ≤ ρ.ints (q.n+3) ∧ ρ.ints (q.n+3) ≤ q.high := by
  simp only [Shape.entry,SignedSlice.bounds,holds_append,Forest.arrays_iff,holds_cons,
    holds_nil,and_true,word_iff,signed_iff,Cross.less,E.eval,eval_literal,and_assoc]

theorem cut_iff (a : Cut) (p : Forest.Piece)
    (start : ∀ τ, Holds τ hs →
        τ.ints (seed a.second a.ns.length (a.ns.length+2)) ≤ ↑a.cap) :
    Valid ((a.block p).emit vs hs) ↔
      Valid (p.emit (vs ++ a.bodyVars) (hs ++ a.body)) := by
  simp only [Cut.block,ArrayCall.valid_append,valid_cons,valid_nil,and_true]
  refine and_iff_right ⟨?_,?_,?_,?_⟩
  · intro τ h
    obtain ⟨base,ini⟩ := holds_append.mp h
    exact Int.le_trans (Int.le_of_eq (Cross.asNum_iff.mp ini).1) (start τ base)
  · intro τ h
    exact (Cut.sub_ok (a := a) (holds_append.mp (holds_append.mp h).1).2).1
  · intro τ h
    exact (Cut.sub_ok (a := a)
      (holds_append.mp (holds_append.mp (holds_append.mp h).1).1).2).2.1
  intro τ h
  exact Grid.dec_word (holds_append.mp (holds_append.mp h).2).2

def Shape.context (q : Shape) := q.entry ++ q.outer.body ++ q.inner.body
def Shape.names (q : Shape) := q.inputs ++ q.outer.bodyVars ++ q.inner.bodyVars

theorem body_iff : Valid q.goals ↔ Valid (q.compute.emit q.names q.context) := by
  rw [Shape.goals,ArrayCall.valid_append,and_iff_right]
  · rw [cut_iff,cut_iff]
    · rfl
    · exact fun _ h => (entry_iff.mp (holds_append.mp h).1).2.2.2.2.2.2.1
    exact fun _ h => (entry_iff.mp h).2.2.2.2.2.1
  intro r mem
  obtain ⟨j,lt,rfl⟩ := List.mem_map.mp mem
  exact WideMix.helper_valid (List.mem_range.mp lt)

def Inside (q : Shape) (ρ : Env) :=
  Lengths ρ q.sizes q.inner.root ∧ q.low ≤ ρ.ints (q.n+3) ∧ ρ.ints (q.n+3) ≤ q.high ∧
  ∃ a b : Nat, ρ.ints (q.outer.r+3) = ↑a ∧ ρ.ints (q.inner.r+3) = ↑b ∧ a < q.u ∧ b < q.v

theorem inside (h : Holds ρ q.context) : Inside q ρ := by
  obtain ⟨first,y⟩ := holds_append.mp h
  obtain ⟨base,x⟩ := holds_append.mp first
  obtain ⟨arrays,_,_,_,_,_,_,l,u⟩ := entry_iff.mp base
  obtain ⟨_,_,a,ha,lt⟩ := Cut.sub_ok (a := q.outer) x
  obtain ⟨_,_,b,hb,le⟩ := Cut.sub_ok (a := q.inner) y
  have start : Lengths ρ q.outer.ns q.outer.s.root :=
    fun j ok => by simpa only [Nat.zero_add] using (arrays j ok).1
  have outer := Cut.lengths (a := q.outer) start (holds_append.mp x).1
  exact ⟨Cut.lengths (a := q.inner) outer (holds_append.mp y).1,l,u,a,b,ha,hb,lt,le⟩

end Makoto.S1.Woven
