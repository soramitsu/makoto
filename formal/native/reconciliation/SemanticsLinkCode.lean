import SemanticsFrames
namespace NiuePay.SemanticsLink
open SemanticsFlow
set_option autoImplicit false
set_option maxRecDepth 65536

/-- Every named entry carries a kernel proof for its complete body. -/
structure Entry where
  name : String
  index : Nat
  proc : Proc
  blocks : Array Block
  valid : validate proc blocks = true

/-- In two large tables every destination has an empty entry mask and
ordinary edges. Check each jump against a bound once and use the mask
fact at any destination, avoiding quadratic indexing in the kernel. -/
def flatExit (n : Nat) (b : Block) (v : View) : Bool :=
  !v.pending && match b.exit with
  | .ret | .trap => true
  | .test _ no => decide (no < n)
  | .jump js => !js.isEmpty && js.all (fun j => decide (j < n))

def flatScan (f : Proc) (n : Nat) (b : Block) (v : View) : List Op → Bool
  | [] => flatExit n b v
  | a::as => allowed f v a && flatScan f n b (advance v a) as

def flat (f : Proc) (p : Array Block) : Bool :=
  !f.cleanup && decide (0 < p.size) &&
    p.toList.all fun b => b.required == 0 && flatScan f p.size b (entry b) b.ops

theorem flatValid {f : Proc} {p : Array Block} (ok : flat f p = true) :
    validate f p = true := by
  simp only [flat,Bool.and_eq_true_iff,Bool.not_eq_true',decide_eq_true_eq,
             List.all_eq_true,beq_iff_eq] at ok
  have mask (i : Nat) (h : i < p.size) : p[i].required = 0 := by
    exact (ok.2 _ (by simp)).1
  have next (n : Nat) (v : View) (clear : v.pending = false) (i : Nat) (h : i < p.size) :
      edge f p n v i = true := by
    simp [edge,Array.getElem?_eq_getElem h,mask i h,clear]
  have endBlock (b : Block) (v : View) (yes : flatExit p.size b v = true) : exits f p b v = true := by
    unfold flatExit at yes
    obtain ⟨clear,good⟩ := Bool.and_eq_true_iff.mp yes
    have safe : v.pending = false := by simpa using clear
    cases h : b.exit with
    | ret | trap => simp [exits,h,safe]
    | test y n =>
      have bound : n < p.size := by simpa [h] using good
      simp [exits,h,safe,next b.distance {v with pending := false} rfl n bound]
    | jump js =>
      rw [h] at good
      obtain ⟨nonempty,all⟩ := Bool.and_eq_true_iff.mp good
      unfold exits
      rw [h]
      exact Bool.and_eq_true_iff.mpr ⟨nonempty,List.all_eq_true.mpr (fun i hi =>
        next _ _ safe i (of_decide_eq_true (List.all_eq_true.mp all i hi)))⟩
  have works (b : Block) (v : View) (ops : List Op)
      (yes : flatScan f p.size b v ops = true) : scan f p b v ops = true := by
    induction ops generalizing v with
    | nil => exact endBlock b v yes
    | cons a rest ih =>
      obtain ⟨allowed,more⟩ := Bool.and_eq_true_iff.mp yes
      exact Bool.and_eq_true_iff.mpr ⟨allowed,ih _ more⟩
  unfold validate
  rw [Array.getElem?_eq_getElem ok.1.2]
  simp only [mask 0 ok.1.2,beq_self_eq_true,ok.1.1,Bool.not_false,Bool.true_or,
             Bool.true_and,List.all_eq_true]
  exact fun b mem => works _ _ _ (ok.2 b mem).2

#print axioms flatValid
end NiuePay.SemanticsLink
