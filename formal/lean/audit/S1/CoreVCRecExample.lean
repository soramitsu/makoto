import CoreVCRecStatements

/-! The entry supplies two independent byte values. Every pair is admitted
and both interpreter variants eventually return exactly twice the first
plus the second. The second component can increase at the reset site. -/
namespace Makoto.S1.CoreVC.Calls.Rec
open Bridge
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

theorem two_bytes {f : Schema.Func} {x y : Int}
    (a : slot f 0 = some (.num .U8)) (b : slot f 1 = some (.num .U8))
    (rx : 0 ≤ x ∧ x ≤ 255) (ry : 0 ≤ y ∧ y ≤ 255) :
    Frame f (initial [x,y]) := by
  intro i v read
  match i with
  | 0 => cases read; exact ⟨_,a,rx⟩
  | 1 => cases read; exact ⟨_,b,ry⟩
  | _+2 => simp [initial] at read

theorem at_five {ds : Schema.Program} {f : Schema.Func} {b : Body}
    (good : Checked ds 32) (pos : ds.fns[5]? = some f)
    (nonentry : (ds.entry == some 5) = false) (seen : body f = some b) :
    ∀ args, Admitted f b args → ∃ t x depth, Answer f b args t x ∧ ∀ m d, 32 ≤ m → depth ≤ d →
      dispatch ds m d 5 args = some (t,x) ∧ direct ds m d 5 args = some (t,x) := by
  have h := good.2 5 f pos
  simp only [nonentry,show ¬ (5 : Nat) < 5 by decide,Bool.false_eq_true,if_false] at h
  obtain ⟨_,other,read,ok⟩ := h
  cases Option.some.inj (seen.symm.trans read)
  exact ok

namespace Climb

def climb := (prog.fns[5]?).get (by core_refl)
def code := (body climb).get (by core_refl)

theorem components_checked :
    components climb = [.localVar 0,.localVar 1] ∧
    code.ret = .num .U16 ∧ code.pre = [] ∧
    Smaller climb (initial [0,1]) (initial [1,0]) ∧
    Smaller climb (initial [1,0]) (initial [1,1]) ∧
    ¬ Smaller climb (initial [1,1]) (initial [1,1]) := by
  have rank : components climb = [.localVar 0,.localVar 1] := by core_refl
  refine ⟨rank,by core_refl,by core_refl,?_⟩
  simp [Smaller,rank,Tuple.Less,value,eval,initial]

theorem all_inputs (x y : Int) (rx : 0 ≤ x ∧ x ≤ 255) (ry : 0 ≤ y ∧ y ≤ 255) :
    Admitted climb code [x,y] ∧
    ∃ t depth, Answer climb code [x,y] t (x*2+y) ∧ (0 ≤ x*2+y ∧ x*2+y ≤ 765) ∧
      ∀ m d, 32 ≤ m → depth ≤ d →
        dispatch prog m d 5 [x,y] = some (t,x*2+y) ∧ direct prog m d 5 [x,y] = some (t,x*2+y) := by
  have arity : climb.params.length = 2 := by core_refl
  have adm : Admitted climb code [x,y] := by
    refine ⟨arity.symm,two_bytes (by core_refl) (by core_refl) rx ry,?_⟩
    rw [components_checked.2.2.1]
    simp [TrueAt]
  obtain ⟨t,v,d,out,done⟩ := at_five (checked prog projected)
    (by core_refl) (by core_refl) (by core_refl) _ adm
  have post := out.2.2.1
  have fst := out.2.2.2.2 0 (by rw [arity]; decide)
  have snd := out.2.2.2.2 1 (by rw [arity]; decide)
  rw [show code.post = [.bin .eq .result
    (.bin .add (.bin .mul (.localVar 0) (.lit 2)) (.localVar 1))] by core_refl] at post
  simp [TrueAt,eval,compute,fst,snd,initial] at post
  subst v
  exact ⟨adm,t,d,out,by omega,done⟩

theorem small_depths :
    (direct prog 32 1 5 [0,0]).map Prod.snd = some 0 ∧
    direct prog 32 2 5 [1,0] = none ∧
    (direct prog 32 3 5 [1,0]).map Prod.snd = some 2 ∧
    (dispatch prog 32 4 5 [1,1]).map Prod.snd = some 3 := by
  refine ⟨?_,?_,?_,?_⟩ <;> core_refl

#print axioms all_inputs
end Climb
end Makoto.S1.CoreVC.Calls.Rec
