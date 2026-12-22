import SplitMixRows

/-! The same three window conditions control the row proof and actual
execution. For an empty grid only the six conversions are reached. -/
namespace Makoto.S1.SplitMix
open Projection
open SignedSlice (Bounds)
open Cross (required required_iff asNum_iff)

variable {q : Shape} {p : Values} {k i j n r u t site : Nat} {ρ : Env} {hs : Cross.Facts}

def Window (n k : Nat) (x y : Int) :=
  0 ≤ x ∧ x < y ∧ (k : Int) + y ≤ n

theorem windows (safe : q.Safe) (input : q.Input p) (left : i < q.u) (right : j < q.v) :
    Window q.n0 (i+j) p.a p.b ∧ Window q.n1 (i+j) p.d p.e ∧ Window q.n2 (i+j) p.f p.g := by
  obtain ⟨a,_,d,_,f,_,ok⟩ := safe
  obtain ⟨w,z,v⟩ := ok (by omega) (by omega)
  unfold pair at w z v
  unfold Shape.Input Bounds.Has at input
  unfold Window
  omega

theorem cast_words (safe : q.Safe) (input : q.Input p) :
    Word 64 p.a ∧ Word 64 p.b ∧ Word 64 p.d ∧ Word 64 p.e ∧ Word 64 p.f ∧ Word 64 p.g := by
  obtain ⟨a,b,d,e,f,g,_⟩ := safe
  unfold Shape.Input Bounds.Has SignedScale.Word at input
  unfold Word
  omega

theorem Shape.conversions_valid (safe : q.Safe) : Valid q.conversions := by
  apply conversions_iff.mpr
  intro k lt e h
  have := cast_words safe (casts_iff.mp h).1.2.2.2.2.2.2.2.2
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [inputsAt] at this <;>
    first | exact this.1 | exact this.2.1 | exact this.2.2.1 | exact this.2.2.2.1 |
      exact this.2.2.2.2.1 | exact this.2.2.2.2.2

theorem Window.base_word {x y : Int} (w : Window n k x y) (small : n ≤ 65535) :
    Word 64 k := by unfold Window at w; unfold Word; omega

theorem Shape.sum_ok (b : q.Bounded) (s : q.Safe) (h : Holds ρ q.body) :
    (word 64 sum).eval ρ 0 := by
  obtain ⟨j,e2,right⟩ := (inner_info h).2.2
  have mid := middle_at (holds_append.mp h).1
  obtain ⟨i,e1,left⟩ := (outer_info mid).2.2
  have input := (casts_iff.mp (conversions_at mid)).1.2.2.2.2.2.2.2.2
  apply (word_iff _ _ _).mpr
  change Word _ (ρ.ints 24 + ρ.ints 31)
  rw [e1,e2,← Int.natCast_add]
  exact (windows s input left right).1.base_word b.1

def Room (ρ : Env) (r i : Nat) :=
  Word 64 (ρ.ints 32 + ρ.ints i) ∧ Word 64 (ρ.ints 32 + ρ.ints (i+1)) ∧
    ρ.ints i < ρ.ints (i+1) ∧ ρ.ints 32 + ρ.ints (i+1) ≤ (ρ.lists r).length

theorem Window.room {x y : Int} (w : Window n k x y) (small : n ≤ 65535)
    (sz : (ρ.lists r).length = n) (base : ρ.ints 32 = ↑k)
    (lo : ρ.ints i = x) (hi : ρ.ints (i+1) = y) : Room ρ r i := by
  unfold Window at w
  unfold Room Word
  omega

theorem Shape.room (b : q.Bounded) (s : q.Safe) (pre : Holds ρ q.granted) :
    Room ρ 26 12 ∧ Room ρ 1 14 ∧ Room ρ 27 16 := by
  obtain ⟨h,add⟩ := holds_append.mp (holds_append.mp pre).1
  obtain ⟨j,e2,right⟩ := (inner_info h).2.2
  obtain ⟨mid,arrays⟩ := holds_append.mp (holds_append.mp (holds_append.mp h).1).1
  obtain ⟨i,e1,left⟩ := (outer_info mid).2.2
  obtain ⟨⟨_,shared,_,_,_,_,_,_,input⟩,casts⟩ := casts_iff.mp (conversions_at mid)
  obtain ⟨first,second,third⟩ := windows s input left right
  simp only [holds_cons,Cross.array_ok] at arrays
  have base : ρ.ints 32 = ↑(i+j) := by
    have eq : ρ.ints 32 = ρ.ints 24 + ρ.ints 31 := (asNum_iff.mp add).1
    rw [eq,e1,e2,Int.natCast_add]
  exact ⟨first.room b.1 arrays.1.1 base (casts 0 (by decide)).1 (casts 1 (by decide)).1,
    second.room b.2.1 shared.1 base (casts 2 (by decide)).1 (casts 3 (by decide)).1,
    third.room b.2.2.1 arrays.2.1.1 base (casts 4 (by decide)).1 (casts 5 (by decide)).1⟩

theorem arg_valid (ok : ∀ e, Holds e hs → Room e r i) : Valid (argRows r u i t site hs) := by
  simp only [argRows,valid_cons,valid_nil,and_true,Row.valid,row,word_iff,endpoint,E.eval,
    holds_append,asNum_iff,Makoto.Seq.len]
  refine ⟨fun e h => (ok e h).1,fun e h => (ok e h.1).2.1,?_,?_⟩
  · intro e h
    rw [h.1.2.1,h.2.1]
    exact Int.add_le_add_left (Int.le_of_lt (ok e h.1.1).2.2.1) _
  intro e h
  rw [h.2.1]
  exact (ok e h.1.1).2.2.2

theorem precondition (lt : ρ.ints i < ρ.ints (i+1)) (facts : Holds ρ (argFacts r u i)) :
    (required r (u+2)).eval ρ 0 := by
  have h := arg_iff.mp facts
  apply (required_iff h.2.1.2.1 h.2.2.2.2).mpr
  change ρ.ints (u+2) < ρ.ints (u+3)
  omega


theorem Shape.sufficient (bound : q.Bounded) (ok : q.Safe) : Valid q.goals := by
  simp only [goals,ArrayCall.valid_append,valid_cons,valid_nil,and_true]
  refine ⟨⟨⟨⟨⟨⟨⟨Chain.helper_valid,conversions_valid ok⟩,control_valid⟩,fun _ h =>
    sum_ok bound ok h⟩,arg_valid (fun _ h => (room bound ok h).1)⟩,
    arg_valid (fun _ h => (room bound ok (holds_append.mp h).1).2.1)⟩,
    arg_valid (fun _ h => (room bound ok (holds_append.mp (holds_append.mp h).1).1).2.2)⟩,?_⟩
  simp only [preconditions,valid_cons,valid_nil,and_true,row,Row.valid,ready,holds_append]
  refine ⟨?_,?_,?_⟩ <;> rintro e ⟨⟨⟨grant,a⟩,d⟩,f⟩ <;> have win := room bound ok grant
  · exact precondition win.1.2.2.1 a
  · exact precondition win.2.1.2.2.1 d
  exact precondition win.2.2.2.2.1 f

end Makoto.S1.SplitMix
