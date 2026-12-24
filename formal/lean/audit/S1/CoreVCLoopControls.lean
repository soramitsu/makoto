import CoreVCLoopExample
import CoreVCLoopStall
import CoreVCLoopDrift
import CoreVCLoopEntry

/-! A stalling loop fails at every budget. The two changes breaking
invariants terminate successfully but compute the wrong outputs. -/
namespace Makoto.S1.CoreVC.Loop
open Bridge
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

namespace Stall

def count := (prog.fns[5]?).get (by core_refl)
def decl := (body count).get (by core_refl)
def code := (decl.stmts.mapM (parse count)).get (by core_refl)

private def first := (decl.stmts[0]?).get (by core_refl)
private def second := (decl.stmts[1]?).get (by core_refl)
private def onlyLoop : Segment → Option Cycle
  | .cycle w => some w
  | _ => none
private def w := ((code[2]?).bind onlyLoop).get (by core_refl)
private def firstState := Bridge.set (initial [1]) 1 1
private def start := Bridge.set firstState 2 0
private def test (s : State) := Bridge.set s 3 1
private def pass (s : State) :=
  Bridge.set (Bridge.set (Bridge.set (Bridge.set s 4 1) 1 1) 5 0) 2 0
private def steady := pass (test start)

private theorem fixed : pass (test steady) = steady := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => rfl

private theorem later {m : Nat} (budget : 32 ≤ m) (d : Nat) :
    iterate count m w d steady = none := by
  have check : execute count 32 w.head steady = some (test steady) := by core_refl
  have flag : eval (test steady) none w.test = some 1 := by core_refl
  have body : execute count 32 w.body (test steady) = some (pass (test steady)) := by core_refl
  rw [fixed] at body
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [iterate]
    simp [exec_mono budget check,flag,guard,exec_mono budget body,ih]

private theorem failed {m : Nat} (budget : 32 ≤ m) (d : Nat) :
    iterate count m w d start = none := by
  have check : execute count 32 w.head start = some (test start) := by core_refl
  have flag : eval (test start) none w.test = some 1 := by core_refl
  have body : execute count 32 w.body (test start) = some steady := by core_refl
  cases d with
  | zero => rfl
  | succ d =>
    rw [iterate]
    simp [exec_mono budget check,flag,guard,exec_mono budget body,later budget d]

private theorem enough {m : Nat} (budget : 32 ≤ m) (d : Nat) :
    run count m d code (initial [1]) = none := by
  have shape : code = [.straight first,.straight second,.cycle w] := by core_refl
  have a : execute count 32 [first] (initial [1]) = some firstState := by core_refl
  have b : execute count 32 [second] firstState = some start := by core_refl
  simp [shape,run,step,exec_mono budget a,exec_mono budget b,failed budget d]

theorem no_result (m d : Nat) : run count m d code (initial [1]) = none := by
  cases h : run count m d code (initial [1]) with
  | none => rfl
  | some t =>
    have bad := run_mono (Nat.le_max_left m 32) (Nat.le_refl d) h
    rw [enough (Nat.le_max_right m 32) d] at bad
    contradiction

theorem unsound : ¬ Checked prog 32 := by
  intro checked
  have adm : Admitted count decl [1] :=
    byte_input (by core_refl) (by core_refl) (by core_refl) _ (by decide)
  have seen : decl.stmts.mapM (parse count) = some code := by core_refl
  obtain ⟨_,_,d,done⟩ := at_five checked (by core_refl) (by core_refl) (by core_refl) seen _ adm
  have ok := (done 32 d (Nat.le_refl _) (Nat.le_refl _)).1
  rw [no_result] at ok
  contradiction

#print axioms no_result
end Stall

namespace Drift

def count := (prog.fns[5]?).get (by core_refl)
def decl := (body count).get (by core_refl)
def code := (decl.stmts.mapM (parse count)).get (by core_refl)

theorem failure : ∃ t, Runs count decl code [1] t 2 ∧ ¬ TrueAt t (some 2) decl.post := by
  let s := (run count 32 2 code (initial [1])).getD (fun _ => none)
  have exec : run count 32 2 code (initial [1]) = some s := by unfold s; core_refl
  have val : eval s none decl.result = some 2 := by unfold s; core_refl
  have orig : s 0 = some 1 := by unfold s; core_refl
  refine ⟨s,⟨⟨_,_,exec⟩,val⟩,?_⟩
  rw [show decl.post = [.bin .eq .result (.localVar 0)] by core_refl]
  simp [TrueAt,eval,compute,orig]

theorem unsound : ¬ Checked prog 32 := by
  intro checked
  have adm : Admitted count decl [1] :=
    byte_input (by core_refl) (by core_refl) (by core_refl) _ (by decide)
  have seen : decl.stmts.mapM (parse count) = some code := by core_refl
  obtain ⟨_,_,d,done⟩ := at_five checked (by core_refl) (by core_refl) (by core_refl) seen _ adm
  obtain ⟨run,val,_,post,_⟩ := done 32 d (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨t,actual,bad⟩ := failure
  obtain ⟨rfl,rfl⟩ := deterministic actual ⟨⟨_,_,run⟩,val⟩
  exact bad post

end Drift
namespace Entry

def count := (prog.fns[5]?).get (by core_refl)
def decl := (body count).get (by core_refl)
def code := (decl.stmts.mapM (parse count)).get (by core_refl)

theorem failure : ∃ t, Runs count decl code [0] t 1 ∧ ¬ TrueAt t (some 1) decl.post := by
  let s := (run count 32 2 code (initial [0])).getD (fun _ => none)
  have exec : run count 32 2 code (initial [0]) = some s := by unfold s; core_refl
  have val : eval s none decl.result = some 1 := by unfold s; core_refl
  have orig : s 0 = some 0 := by unfold s; core_refl
  refine ⟨s,⟨⟨_,_,exec⟩,val⟩,?_⟩
  rw [show decl.post = [.bin .eq .result (.localVar 0)] by core_refl]
  simp [TrueAt,eval,compute,orig]

theorem unsound : ¬ Checked prog 32 := by
  intro checked
  have adm : Admitted count decl [0] :=
    byte_input (by core_refl) (by core_refl) (by core_refl) _ (by decide)
  have seen : decl.stmts.mapM (parse count) = some code := by core_refl
  obtain ⟨_,_,d,done⟩ := at_five checked (by core_refl) (by core_refl) (by core_refl) seen _ adm
  obtain ⟨run,val,_,post,_⟩ := done 32 d (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨t,actual,bad⟩ := failure
  obtain ⟨rfl,rfl⟩ := deterministic actual ⟨⟨_,_,run⟩,val⟩
  exact bad post

end Entry
end Makoto.S1.CoreVC.Loop
