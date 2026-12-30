import DataRankedCursor

/-! Finite ranges for the results of wrapped machine operations.
    The lists are witnesses in a proposition. The executable check
    inspects the expression and never enumerates machine words. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.FiniteChain
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def words (w : Nat) : List Image := (List.range (2^w)).map (fun n : Nat => .int n)

theorem contained (w : Nat) (v : Int) : Image.int (wrap false w v) ∈ words w := by
  let z := v % (2:Int)^w
  have pos : 0 < (2:Int)^w := Int.pow_pos (by decide)
  have lo : 0 ≤ z := Int.emod_nonneg v (by omega)
  have hi : z < (2:Int)^w := Int.emod_lt_of_pos v pos
  have cast : ((2^w : Nat) : Int) = (2:Int)^w := by simp
  refine List.mem_map.mpr ⟨z.toNat,List.mem_range.mpr (by omega),?_⟩
  rw [Int.toNat_of_nonneg lo]
  rfl

theorem bitOr (a b : Int) : Image.int (wordMean .BitOr .U64 a b) ∈ words 64 :=
  contained 64 _

theorem bitXor (a b : Int) : Image.int (wordMean .BitXor .U16 a b) ∈ words 16 :=
  contained 16 _

theorem shift (a b : Int) : Image.int (wordMean .ShlWrap .U16 a b) ∈ words 16 :=
  contained 16 _

def bounded16 : Spec → Bool
  | ⟨.Let t ⟨.Machine .ShlWrap .U16 [_,_],_,_⟩
       ⟨.If _ ⟨.Machine .BitXor .U16 [_,_],_,_⟩ ⟨.Bound id,_,_⟩,_,_⟩,_,_⟩ => id == t.id
  | _ => false

theorem range16 {p : Program} {M : Meaning} {v : View} {e : Spec} (ok : bounded16 e = true) :
    @mean M p v e ∈ words 16 := by
  unfold bounded16 at ok
  split at ok <;> try contradiction
  rw [beq_iff_eq] at ok
  simp only [mean,either,View.bind,ok,if_true]
  split
  · exact bitXor _ _
  · exact shift _ _

#print axioms contained
#print axioms range16
end Makoto.S1.Raw.Full.Goal.Ranked.FiniteChain
