import DataRankedPhaseInfer

/-! Number the combinations of level and parameter choices without
    constructing a Cartesian product. The first declaration varies
    fastest. A finite table has a canonical zero outside its rows. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.Phase
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Synthesis

abbrev Choice := Nat × Nat
abbrev Grid := List (List Choice)

def count : Grid → Nat
  | [] => 1
  | row::rest => row.length * count rest

def pick : Grid → Nat → Nat → Choice
  | [],_,_ => (0,0)
  | row::_,trial,0 => row[trial % row.length]?.getD (0,0)
  | row::rest,trial,i+1 => pick rest (trial / row.length) i

def Allowed (grid : Grid) (x : Nat → Choice) : Prop :=
  ∀ i, match grid[i]? with
    | some row => x i ∈ row
    | none => x i = (0,0)

variable {grid : Grid} {x : Nat → Choice} {trial : Nat}

theorem head {row : List Choice} :
    Allowed (row::grid) x ↔ x 0 ∈ row ∧ Allowed grid (fun i => x (i+1)) := by
  constructor
  · intro ok
    exact ⟨ok 0,fun i => ok (i+1)⟩
  rintro ⟨a,b⟩ (_|i)
  · exact a
  exact b i

theorem legal (bound : trial < count grid) : Allowed grid (pick grid trial) := by
  induction grid generalizing trial with
  | nil => exact fun _ => rfl
  | cons row rest ih =>
    rw [count] at bound
    have positive : 0 < row.length := by
      apply Nat.pos_of_ne_zero
      intro bad
      simp [bad] at bound
    apply head.mpr
    constructor
    · rw [pick,List.getElem?_eq_getElem (Nat.mod_lt _ positive)]
      exact List.getElem_mem _
    exact ih (Nat.div_lt_of_lt_mul bound)

theorem numbered (ok : Allowed grid x) :
    ∃ trial < count grid, pick grid trial = x := by
  induction grid generalizing x with
  | nil =>
    refine ⟨0,Nat.zero_lt_one,?_⟩
    funext i
    exact (show x i = (0,0) from ok i).symm
  | cons row rest ih =>
    obtain ⟨first,tail⟩ := head.mp ok
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp first
    obtain ⟨j,hj,rows⟩ := ih tail
    have pos : 0 < row.length := by omega
    refine ⟨i + row.length * j,?_,?_⟩
    · rw [count]
      have le := Nat.mul_le_mul_left row.length hj
      rw [Nat.mul_succ] at le
      omega
    funext k
    cases k with
    | zero =>
      rw [pick,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,List.getElem?_eq_getElem hi,e]
      rfl
    | succ k =>
      rw [pick,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hi,Nat.zero_add]
      exact congrFun rows k

theorem finite : Allowed grid x ↔ ∃ trial < count grid, pick grid trial = x := by
  refine ⟨numbered,?_⟩
  rintro ⟨_,bound,rfl⟩
  exact legal bound

#print axioms head
#print axioms legal
#print axioms numbered
#print axioms finite
end Synthesis
end Makoto.S1.Raw.Full.Goal.Ranked.Phase
