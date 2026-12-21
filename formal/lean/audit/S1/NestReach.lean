import NestModels
import ForestPosts

/-! Realize a fresh cut for every counter admitted by its invariant.
The accumulated addition must fit even when the next loop is empty. -/
namespace Makoto.S1.Nest
open Projection
open Multi (Cell Fills fills_append fills_cons scalar envOf full)
open Forest (size)

variable {q : Shape} {s : Scope} {ρ : Env} {d : Layer} {ds : List Layer}
  {f : Color} {k u n : Nat}

def ControlOK (q : Shape) (s : Scope) (d : Layer) :=
  (∀ ρ, Holds ρ (s.initFacts q d) → ρ.ints s.base ≤ ↑d.cap) ∧
  ∀ ρ, Holds ρ (s.subFacts q d) → (word 64 (s.plus q)).eval ρ 0

theorem control_ok (h : Valid (s.control q d ds)) : ControlOK q s d := by
  simp only [Scope.control,valid_cons,valid_nil,and_true] at h
  exact ⟨h.1,h.2.2.2.2⟩

theorem Reach.entry (h : Reach q s k u) (bound : q.Bounded) (ok : ControlOK q s d) :
    d.seed q.l q.m ≤ d.cap := by
  obtain ⟨xs,width,real⟩ := h (fun _ => 0) (fun _ => Nat.zero_lt_succ 255)
  let cells := xs ++ [scalar (d.seed q.l q.m)]
  obtain ⟨a,b⟩ := fills_append.mp (full cells)
  rw [Nat.zero_add,width] at b
  have val : (envOf cells).ints s.base = ↑(d.seed q.l q.m) := (fills_cons.mp b).1.1
  have le := ok.1 _ ((real _ a).seed (d := d) bound val)
  rw [val] at le
  exact Int.ofNat_le.mp le

def nextCells (q : Shape) (d : Layer) (f : Color) (n u : Nat) :=
  cutCells q d f (n+1) ++ [scalar n,scalar n,scalar (u+n)]

theorem next_width : s.base + (nextCells q d f n u).length = (s.push q d).base := by
  rw [nextCells,List.length_append,← Nat.add_assoc,cut_width]
  rfl

theorem Fixed.next (a : Fixed q s k u f ρ) (bound : q.Bounded) (small : ∀ j, f j < 256)
    (ok : ControlOK q s d) (cap : d.cap < 2^64) (lt : n < d.cap)
    (h : Fills ρ s.base (nextCells q d f n u)) :
    u+n < 2^64 ∧ Fixed q (s.push q d) n (u+n) f ρ := by
  rw [nextCells,fills_append,cut_width] at h
  obtain ⟨cut,val,current⟩ := a.cut bound small cap lt h.1
  simp only [Nat.succ_pos,decide_true] at cut
  have cells := h.2
  simp only [fills_cons,Cell.read,scalar] at cells
  obtain ⟨⟨t,_⟩,⟨cnt,_⟩,⟨sum,_⟩,_⟩ := cells
  have sub : Holds ρ (s.subFacts q d) :=
    holds_append.mpr ⟨cut,Grid.down_model lt cap val t cnt⟩
  have eq : (s.plus q).eval ρ 0 = ↑(u+n) := by
    simp [Scope.plus,E.eval,a.pt.2,show ρ.ints (s.slot q+3) = _ from cnt]
  have wordOk := (word_iff _ _ _).mp (ok.2 ρ sub)
  rw [eq] at wordOk
  change Word 64 ((u+n : Nat) : Int) at wordOk
  refine ⟨by unfold Word at wordOk; omega,
    holds_append.mpr ⟨sub,Cross.asNum_iff.mpr ?_⟩,⟨cnt,sum⟩,a.i,a.j,a.x,a.entry,current⟩
  rw [eq,show ρ.ints (s.slot q+4) = _ from sum]
  exact ⟨rfl,wordOk⟩

theorem Reach.advance (reach : Reach q s k u) (bound : q.Bounded) (ok : ControlOK q s d)
    (cap : d.cap < 2^64) (lt : n < d.cap) :
    u+n < 2^64 ∧ Reach q (s.push q d) n (u+n) := by
  have model (f : Color) (small : ∀ j, f j < 256) :
      ∃ xs : List Cell, xs.length = (s.push q d).base ∧
        ∀ ρ, Fills ρ 0 xs → u+n < 2^64 ∧ Fixed q (s.push q d) n (u+n) f ρ := by
    obtain ⟨xs,width,real⟩ := reach f small
    refine ⟨xs ++ nextCells q d f n u,by rw [List.length_append,width,next_width],?_⟩
    intro ρ h
    rw [fills_append,Nat.zero_add,width] at h
    exact (real _ h.1).next bound small ok cap lt h.2
  constructor
  · obtain ⟨xs,_,h⟩ := model (fun _ => 0) (fun _ => Nat.zero_lt_succ 255)
    exact (h _ (full xs)).1
  intro f small
  obtain ⟨xs,width,real⟩ := model f small
  exact ⟨xs,width,fun ρ h => (real ρ h).2⟩

theorem Shape.exit_iff (bound : q.Bounded) : Valid q.exit ↔ q.PostsOK := by
  let view : Forest.Shape := ⟨q.sizes,.straight 0,.done,q.posts⟩
  let d := q.layers.headD ⟨false,0⟩
  apply Forest.posts_iff (q := view) (post_roots bound)
  · have cap : d.cap < 2^64 := by
      have mem : d ∈ q.layers := by
        have ne := bound.2.2.2.1
        unfold d
        cases h : q.layers with
        | nil => exact False.elim (ne h)
        | cons => exact List.mem_cons_self
      exact bound.2.2.2.2.1 _ mem
    obtain ⟨xs,width,real⟩ := first_reach bound (fun _ => 0) (fun _ => Nat.zero_lt_succ 255)
    obtain ⟨a,b⟩ := fills_append.mp (full (xs ++ cutCells q d (fun _ => 0) 0))
    rw [Nat.zero_add,width] at b
    exact ⟨_,((real _ a).cut bound (fun _ => Nat.zero_lt_succ 255) cap (Nat.zero_le _) b).1⟩
  intro ρ h
  have init := (initial_iff.mp (init_prefix h)).1
  exact cut_lengths ⟨init.1,init.2.2.2.2⟩ h

end Makoto.S1.Nest
