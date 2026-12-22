import OpenLoansSample

/-! Instantiation at main and its nested update. No callee input
hypothesis appears at either invocation. -/
namespace Makoto.S1.CoreVC.Native.OpenLoans.Sample
open Bridge
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 100000000
open Mutable.OpenLoans

def first := Bridge.set (initial []) 0 9
def sent := Bridge.set first 1 17
def outer : Mutable.OpenLoans.Site :=
  ⟨2,none,6,[⟨.RefMut,.reg 0⟩,⟨.Ref,.reg 1⟩]⟩
def inner : Mutable.OpenLoans.Site :=
  ⟨0,none,5,[⟨.RefMut,.reg 0⟩,⟨.Value,.reg 1⟩]⟩
def child := Mutable.incoming outer.args sent

def assertion : Bridge.Formula := .binary .eq (.reg 0) (.num 17)

theorem main_shape : mainFn.body = .seq (.atom (.put 0 0 (.num 9)))
    (.seq (.atom (.put 1 1 (.num 17)))
      (.seq (.atom outer.step) (.seq (.atom (.check 3 assertion)) (.ret 4 none)))) :=
  by core_refl

theorem start : Mutable.OpenLoans.Admitted table 7 (initial []) := by
  obtain ⟨i,_,_,e,_,_,_,adm,_⟩ := verified.2.main
  cases Option.some.inj (e.symm.trans positions.2.2.2)
  exact adm

theorem first_run : Runs table 7 mainFn (.atom (.put 0 0 (.num 9))) (initial []) first .next :=
  ⟨True,.yes rfl (.act rfl)⟩
theorem second_run : Runs table 7 mainFn (.atom (.put 1 1 (.num 17))) first sent .next :=
  ⟨True,.yes rfl (.act rfl)⟩

theorem outer_path : At table 7 mainFn (initial []) outer sent := by
  rw [At,main_shape]
  exact .under (.second first_run) (.under (.second second_run) (.under .first .here))

theorem inner_path : At table 6 update child inner child := by
  rw [At,show update.body = .seq (.atom inner.step) (.ret 1 none) by core_refl]
  exact .under .first .here

theorem nested : Stack table 7 (initial []) 6 child ∧
    Stack table 7 (initial []) 5 (Mutable.incoming inner.args child) ∧
    Transfer table 7 mainFn (initial []) outer sent update ∧
    Transfer table 6 update child inner child put := by
  have first : Stack table 7 (initial []) 6 child :=
    .push .start positions.2.2.1 outer_path
  have next : Stack table 7 (initial []) 5 (Mutable.incoming inner.args child) :=
    .push first positions.2.1 inner_path
  have calls := verified.2.calls 7 (initial []) start
  obtain ⟨_,g,call⟩ := (calls 7 _ .start).2.2 mainFn positions.2.2.1 _ _ outer_path
  obtain ⟨_,f,sub⟩ := (calls 6 _ first).2.2 update positions.2.1 _ _ inner_path
  cases Mutable.Entry.proc.inj (Option.some.inj (call.target.symm.trans positions.2.1))
  cases Mutable.Entry.proc.inj (Option.some.inj (sub.target.symm.trans positions.1))
  exact ⟨first,next,call,sub⟩

theorem updated :
    ∃ t, Runs table 7 mainFn (.atom outer.step) sent t .next ∧ t 0 = some 17 ∧ t 1 = some 17 := by
  have call := nested.2.2.1
  obtain ⟨t,ran⟩ := call.call
  obtain ⟨out,v,⟨g,body⟩,rfl⟩ := (call.exactReturn t).mp ran
  have allowed : Bridge.wf 9 ∧ Bridge.wf 17 := by decide
  have childInput : Mutable.incoming outer.args sent = initial [9,17] := rfl
  have output := ((everyWord 9 17 allowed.1 allowed.2).2 out g v (childInput ▸ body)).2.1
  obtain ⟨_,⟨_,_,_,_,write,same,_⟩,_⟩ := call.every out v g body
  have edit : (0,0) ∈ Owned.edits outer.args := by decide
  have off : ∀ k, (k,1) ∉ Owned.edits outer.args := by
    intro k
    rw [show Owned.edits outer.args = [(0,0)] by decide]
    simp
  exact ⟨_,ran,(write 0 0 edit).2.2.1.trans output,same 1 (by decide) off⟩

theorem executes :
    ∃ t g, Makoto.S1.Run (Mutable.program table) (Mutable.block 7 mainFn)
      (initial []) t (.ret 0) g ∧ g ∧ t 0 = some 17 ∧ t 1 = some 17 := by
  obtain ⟨t,⟨h,run⟩,left,right⟩ := updated
  obtain ⟨u,one⟩ := first_run
  obtain ⟨v,two⟩ := second_run
  have full : Runs table 7 mainFn mainFn.body (initial []) t (.ret 0) := by
    rw [main_shape]
    exact ⟨_,.seq one (.seq two (.seq run (.seq .check .ret)))⟩
  obtain ⟨proof,done⟩ := full
  have safe := verified.2.correct.safe 7 (initial []) start
  rw [show (Mutable.program table).lookup 7 = Mutable.function 7 mainFn by
    simp [Mutable.program,positions.2.2.1]] at safe
  exact ⟨t,proof,done,(safe _ _ _ done).1,left,right⟩

#print axioms main_shape
#print axioms start
#print axioms outer_path
#print axioms inner_path
#print axioms nested
#print axioms updated
#print axioms executes
end Makoto.S1.CoreVC.Native.OpenLoans.Sample
