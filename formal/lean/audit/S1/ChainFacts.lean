import ChainOuter

/-! At a successful switch both splices must preserve length. At a failed
switch the two joined roots must equal the incoming roots. -/
namespace Makoto.S1.Chain
open Projection
open Cross (Vars Facts test someTest lengthEq array less asNum dec rank bounds part required)

variable {ρ : Env} {g : Call} {s : Cursor} {cs : List Call} {hs : Facts}
  {x y : E .prop} {old new dst : Nat} {sizes : Nat → Nat}

theorem helper_valid : Valid helper := by
  simp only [helper,valid_cons,valid_nil,and_true]
  refine ⟨?_,?_,?_⟩ <;> intro τ h <;>
    simp only [row,holds_append,holds_cons,holds_nil,and_true] at h
  · exact h.2.2.2.2.1
  · exact h.1.1.2.2.2.2.2.1
  · exact h.1.1.1.1.2.2.2.2.2.2

theorem edges_iff : Holds ρ (edges x y hs) ↔
    (x.eval ρ 0 ∨ y.eval ρ 0) ∧ (x.eval ρ 0 → Holds ρ hs) := by
  rw [edges,holds_append,Cross.holds_one,E.eval]
  apply and_congr_right
  intro _
  constructor
  · exact fun h yes e mem => (show x.eval ρ 0 → e.eval ρ 0 from
      h _ (List.mem_map_of_mem mem)) yes
  · intro h e mem
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp mem
    exact fun yes => h yes a m

theorem choose_iff : Holds ρ (chooseRoot x y old new dst) ↔
    (x.eval ρ 0 → ρ.lists dst = ρ.lists new) ∧
    (y.eval ρ 0 → ρ.lists dst = ρ.lists old) := by
  rw [chooseRoot,holds_cons,Cross.holds_one]
  rfl

def Lengths (ρ : Env) (sizes rs : Nat → Nat) :=
  ∀ j, j < 3 → (ρ.lists (rs j)).length = sizes j

def Chosen (ρ : Env) (i old new dst : Nat) :=
  (ρ.options i ≠ none → ρ.lists dst = ρ.lists new) ∧
  (ρ.options i = none → ρ.lists dst = ρ.lists old)

theorem after_iff :
    Holds ρ (s.after g) ↔
      (Holds ρ s.alloc ∧ (ρ.options (s.base+1) ≠ none →
        Holds ρ (Cross.unpack s.base ++ s.ranges g ++ s.restoreFacts g))) ∧
      Chosen ρ (s.base+1) (s.root g.a) (g.left (s.base+11)) (g.left (s.base+13)) ∧
      Chosen ρ (s.base+1) (s.root g.c) (g.right (s.base+11)) (g.right (s.base+13)) := by
  simp only [Cursor.after,holds_append,edges_iff]
  split <;> simp only [holds_append,choose_iff,someTest,E.eval,Chosen] <;>
    cases ρ.options (s.base+1) <;> simp [and_comm]

theorem restored_lengths (rng : Holds ρ (s.ranges g)) (ret : Holds ρ (s.restoreFacts g)) :
    (ρ.lists (g.left (s.base+11))).length = (ρ.lists (s.root g.a)).length ∧
    (ρ.lists (g.right (s.base+11))).length = (ρ.lists (s.root g.c)).length := by
  simp only [Cursor.ranges,holds_append] at rng
  obtain ⟨⟨a,_⟩,c⟩ := rng
  obtain ⟨⟨_,alo⟩,_,aord,ahi⟩ := Cross.bounds_iff.mp a
  obtain ⟨⟨_,clo⟩,_,cord,chi⟩ := Cross.bounds_iff.mp c
  simp only [Cursor.restoreFacts,holds_cons,holds_nil,and_true] at ret
  obtain ⟨_,_,_,_,la,lc,ua,uc⟩ := ret
  rw [show ρ.lists (g.left (s.base+11)) = _ from ua,
    show ρ.lists (g.right (s.base+11)) = _ from uc]
  exact ⟨splice_size alo.1 aord ahi la,splice_size clo.1 cord chi lc⟩

theorem after_lengths (pre : Lengths ρ sizes s.root) (h : Holds ρ (s.after g)) :
    Lengths ρ sizes (s.next g).root := by
  obtain ⟨⟨_,yes⟩,a,c⟩ := after_iff.mp h
  have len (ok : ρ.options (s.base+1) ≠ none) := by
    obtain ⟨before,after⟩ := holds_append.mp (yes ok)
    exact restored_lengths (holds_append.mp before).2 after
  intro j hj
  simp only [Cursor.next]
  split
  · rename_i eq
    subst j
    by_cases skip : ρ.options (s.base+1) = none
    · rw [a.2 skip]; exact pre _ hj
    · rw [a.1 skip,(len skip).1]; exact pre _ hj
  split
  · rename_i eq
    subst j
    by_cases skip : ρ.options (s.base+1) = none
    · rw [c.2 skip]; exact pre _ hj
    · rw [c.1 skip,(len skip).2]; exact pre _ hj
  exact pre _ hj

theorem trace_lengths (pre : Lengths ρ sizes s.root) (h : Holds ρ (traceFacts s cs)) :
    Lengths ρ sizes (s.last cs).root := by
  induction cs generalizing s with
  | nil => exact pre
  | cons g gs ih =>
    obtain ⟨a,t⟩ := holds_append.mp h
    exact ih (after_lengths pre a) t

end Makoto.S1.Chain
