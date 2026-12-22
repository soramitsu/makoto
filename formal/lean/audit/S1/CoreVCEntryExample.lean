import CoreVCEntryObserved

/-! Both invocations in the released main terminate. Identify their results
from the discharged loop postcondition and bind them to the four local slots. -/
namespace Makoto.S1.CoreVC.Native.Entry.Sample
open Bridge
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

theorem count_result (x : Int) (range : 0 ≤ x ∧ x ≤ 255) :
    ∃ t, Auto.Runs actual 5 count decl [x] t x := by
  have arity : count.params.length = 1 := by core_refl
  have first : slot count 0 = some (.num .U8) := by core_refl
  have pre : decl.pre = [] := by core_refl
  have adm : Admitted count decl [x] := by
    refine ⟨arity.symm,?_,by simp [TrueAt,pre]⟩
    intro i v seen
    cases i with
    | zero => cases seen; exact ⟨_,first,range⟩
    | succ => simp [initial] at seen
  obtain ⟨b,read,all⟩ := verified.1 5 count (by decide) (by
    rw [show actual.entry = some 6 by core_refl]
    decide) (by core_refl)
  have found : body count = some decl := by core_refl
  cases Option.some.inj (found.symm.trans read)
  obtain ⟨t,v,answer,only⟩ := all [x] adm
  obtain ⟨_,_,post,_,keep⟩ := answer
  have zero := keep 0 (by rw [arity]; decide)
  rw [show decl.post = [.bin .eq .result (.localVar 0)] by core_refl] at post
  simp [TrueAt,eval,compute,zero,initial] at post
  subst v
  exact ⟨t,(only _ _).mpr ⟨rfl,rfl⟩⟩

def arg (s : String) : List Schema.Arg := [.Value (.Const (.Int s .U8))]

def finalState := Bridge.set (Bridge.set
  (Bridge.set (Bridge.set (initial []) 0 9) 1 9) 2 255) 3 255

theorem caller_code : cmds =
    [.call 0 5 (arg "9"), .copy 1 0, .call 2 5 (arg "255"), .copy 3 2, .finish] :=
  by core_refl

theorem concrete :
    ∃ l r, ∀ t tr, Runs actual caller cmds (initial []) t tr ↔ t = finalState ∧
      tr = [⟨5,[9],l,9⟩,⟨5,[255],r,255⟩] := by
  obtain ⟨l,first⟩ := count_result 9 (by decide)
  obtain ⟨r,second⟩ := count_result 255 (by decide)
  have pos : actual.fns[5]? = some count := by core_refl
  have read : body count = some decl := by core_refl
  have thisRun : Runs actual caller cmds (initial []) finalState
      [⟨5,[9],l,9⟩,⟨5,[255],r,255⟩] := by
    rw [caller_code]
    exact .call pos read (by core_refl) first (.copy (x := 9) rfl
      (.call pos read (by core_refl) second (.copy (x := 255) rfl (.finish _))))
  obtain ⟨i,f,code,idx,atFn,_,seen,u,tr,_,_,only⟩ := verified.2
  cases Option.some.inj ((show actual.entry = some 6 by core_refl).symm.trans idx)
  cases Option.some.inj ((show actual.fns[6]? = some caller by core_refl).symm.trans atFn)
  cases Option.some.inj ((show program caller = some cmds by core_refl).symm.trans seen)
  obtain ⟨eq,events⟩ := (only _ _).mp thisRun
  rw [← eq,← events] at only
  exact ⟨l,r,only⟩

theorem locals :
    ∃ t tr, Runs actual caller cmds (initial []) t tr ∧
      [t 0,t 1,t 2,t 3] = [some 9,some 9,some 255,some 255] := by
  obtain ⟨l,r,only⟩ := concrete
  exact ⟨_,_,(only _ _).mpr ⟨rfl,rfl⟩,rfl⟩

#print axioms count_result
#print axioms caller_code
#print axioms concrete
#print axioms locals
end Makoto.S1.CoreVC.Native.Entry.Sample
