import CoreVCLoopStatements
import CoreVCLoopOutcomes

/-! The widened accumulator returns exactly the starting byte. The
conclusion for all inputs follows from the observed statement proofs,
independently of the example evaluations at small iteration counts. -/
namespace Makoto.S1.CoreVC.Loop
open Bridge
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

theorem at_five {ds : Schema.Program} {f : Schema.Func} {b : Body} {code : List Segment}
    (ok : Checked ds 32) (pos : ds.fns[5]? = some f) (nonentry : (ds.entry == some 5) = false)
    (read : body f = some b) (parsed : b.stmts.mapM (parse f) = some code) :
    ∀ args, Admitted f b args → ∃ t x ticks, ∀ m d, 32 ≤ m → ticks ≤ d →
      Returns f b code args t x m d := by
  have h := ok.2 5 f pos
  simp only [nonentry,show ¬ (5 : Nat) < 5 by decide,Bool.false_eq_true,if_false] at h
  obtain ⟨_,_,_,dec,prog,answer⟩ := h
  cases Option.some.inj (read.symm.trans dec)
  cases Option.some.inj (parsed.symm.trans prog)
  exact answer

theorem byte_input {f : Schema.Func} {b : Body} (arity : f.params.length = 1)
    (first : slot f 0 = some (.num .U8)) (pre : b.pre = []) (x : Int)
    (h : 0 ≤ x ∧ x ≤ 255) : Admitted f b [x] := by
  refine ⟨arity.symm,?_,by simp [TrueAt,pre]⟩
  intro i v seen
  cases i with
  | zero => cases seen; exact ⟨_,first,h⟩
  | succ => simp [initial] at seen

namespace Count

def count := (prog.fns[5]?).get (by core_refl)
def decl := (body count).get (by core_refl)
def code := (decl.stmts.mapM (parse count)).get (by core_refl)

theorem all_inputs (x : Int) (rx : 0 ≤ x ∧ x ≤ 255) :
    Admitted count decl [x] ∧
    ∃ t ticks, ∀ m d, 32 ≤ m → ticks ≤ d → Returns count decl code [x] t x m d := by
  have arity : count.params.length = 1 := by core_refl
  have adm : Admitted count decl [x] := byte_input arity (by core_refl) (by core_refl) x rx
  have seen : decl.stmts.mapM (parse count) = some code := by core_refl
  obtain ⟨t,v,d,done⟩ := at_five (checked prog projected) (by core_refl) (by core_refl)
    (by core_refl) seen _ adm
  obtain ⟨_,_,_,ens,_,keep⟩ := done 32 d (Nat.le_refl _) (Nat.le_refl _)
  have zero := keep 0 (by rw [arity]; decide)
  rw [show decl.post = [.bin .eq .result (.localVar 0)] by core_refl] at ens
  simp [TrueAt,eval,compute,zero,initial] at ens
  subst v
  exact ⟨adm,t,d,done⟩

theorem unique_result (x : Int) (rx : 0 ≤ x ∧ x ≤ 255) :
    ∃ t, ∀ u y, Runs count decl code [x] u y ↔ u = t ∧ y = x := by
  obtain ⟨_,t,d,all⟩ := all_inputs x rx
  obtain ⟨exec,val,_⟩ := all 32 d (Nat.le_refl _) (Nat.le_refl _)
  have got : Runs count decl code [x] t x := ⟨⟨_,_,exec⟩,val⟩
  refine ⟨t,fun u y => ⟨fun other => deterministic other got,?_⟩⟩
  rintro ⟨rfl,rfl⟩
  exact got

def result (d : Nat) (x : Int) : Option Int := do
  let s ← run count 32 d code (initial [x])
  eval s none decl.result

theorem boundaries :
    result 0 0 = none ∧ result 1 0 = some 0 ∧
    result 2 2 = none ∧ result 3 2 = some 2 ∧
    (∃ t, ∀ u y, Runs count decl code [255] u y ↔ u = t ∧ y = 255) :=
  ⟨by core_refl,by core_refl,by core_refl,by core_refl,unique_result 255 (by decide)⟩

#print axioms unique_result
end Count
end Makoto.S1.CoreVC.Loop
