import ChainGuards
import MultiLayout

/-! Allocate at just the site being tested. The valuation still
satisfies all earlier switches, with both joined roots unchanged. -/
namespace Makoto.S1.Chain
open Projection
open Cross (Vars Facts test someTest lengthEq array less asNum dec rank bounds part required)

open Multi (Cell Fills fills_cons fills_append scalar arrays zeros)

variable {ρ : Env} {g : Call} {s : Cursor} {sizes rs : Nat → Nat} {u k : Nat}

def Zero (ρ : Env) (sizes rs : Nat → Nat) :=
  ∀ i, i < 3 → ρ.lists (rs i) = zeros (sizes i)

theorem Zero.lengths (h : Zero ρ sizes rs) : Lengths ρ sizes rs := by
  intro i hi
  rw [h i hi,zeros,List.length_replicate]

def cells (sizes : Nat → Nat) (k : Nat) (g : Call) : List Cell :=
  [scalar 0,scalar 0,scalar 0,scalar k,scalar g.hiA,scalar k,scalar g.hiB,
    scalar k,scalar g.hiC,scalar 0,scalar 0,scalar 0,scalar 0] ++
  if g.a < g.c then arrays (sizes g.a) (sizes g.c) else arrays (sizes g.c) (sizes g.a)

structure Slots (ρ : Env) (sizes : Nat → Nat) (s : Cursor) (g : Call) (k : Nat) : Prop where
  box : ρ.ints (s.base+2) = 0
  loA : ρ.ints (s.base+3) = ↑k
  hiA : ρ.ints (s.base+4) = ↑g.hiA
  loB : ρ.ints (s.base+5) = ↑k
  hiB : ρ.ints (s.base+6) = ↑g.hiB
  loC : ρ.ints (s.base+7) = ↑k
  hiC : ρ.ints (s.base+8) = ↑g.hiC
  a : ρ.lists (g.left (s.base+13)) = zeros (sizes g.a)
  c : ρ.lists (g.right (s.base+13)) = zeros (sizes g.c)

theorem slots (layout : Fills ρ s.base (cells sizes k g)) : Slots ρ sizes s g k := by
  obtain ⟨head,pair⟩ := fills_append.mp layout
  simp only [fills_cons] at head
  obtain ⟨_,_,z,a,b,c,d,e,f,_⟩ := head
  refine ⟨z.1,a.1,b.1,c.1,d.1,e.1,f.1,?_,?_⟩
  all_goals
    simp only [Call.left,Call.right]
    split at pair
    · rename_i h
      simp only [h,↓reduceIte]
      first | exact pair.zero.1 | exact pair.zero.2
    · rename_i h
      simp only [h,↓reduceIte]
      first | exact pair.zero.1 | exact pair.zero.2

def pick (ρ : Env) (u : Nat) : Env :=
  {ρ with options := fun j => if u = j ∨ u+1 = j then some 0 else none}

theorem granted (x : ρ.ints 4 = 0) (z : ρ.ints (s.base+2) = 0) :
    Holds (pick ρ s.base) s.grant := by
  simp [Cursor.grant,Cursor.alloc,Cross.unpack,holds_cons,holds_nil,
    someTest,word_iff,E.eval,pick,x,z,Word] <;> omega

theorem skipped (later : s.base+15 ≤ u) (ord : g.Ordered)
    (roots : Zero ρ sizes s.root) (lay : Slots ρ sizes s g k) :
    Holds (pick ρ u) (s.after g) ∧ Zero ρ sizes (s.next g).root := by
  have off : (pick ρ u).options (s.base+1) = none := by
    simp only [pick,ite_eq_right_iff]
    intros; exfalso; omega
  constructor
  · rw [after_iff]
    refine ⟨⟨?_,fun on => False.elim (on off)⟩,?_,?_⟩
    · have empty : (pick ρ u).options s.base = none := by
        simp only [pick,ite_eq_right_iff]
        intros; exfalso; omega
      simp [Cursor.alloc,holds_cons,holds_nil,E.eval,off,empty]
    · exact ⟨fun on => False.elim (on off),fun _ => lay.a.trans (roots _ ord.1).symm⟩
    · exact ⟨fun on => False.elim (on off),fun _ => lay.c.trans (roots _ ord.2.2.1).symm⟩
  · intro i hi
    simp only [Cursor.next]
    split
    · subst i; exact lay.a
    split
    · subst i; exact lay.c
    exact roots i hi

end Makoto.S1.Chain
