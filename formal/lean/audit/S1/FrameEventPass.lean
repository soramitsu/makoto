import FrameEventDispatch

/-! One pass through the frame loop. Empty blocks pop for free.
    Step::Enter from a loop head installs a block after updating
    the phase of the loop underneath it. -/

namespace NativeProof.Frames.Storage.Memory.Events
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

inductive Pass (eval : Evaluator) (p : Program) : World → World → Prop where
  | block {h n s k l rest stmts} :
      Pass eval p (active h n s (k ++ [.block stmts stmts.length]) l rest) (active h n s k l rest)
  | instruction {h n s k l rest} {stmts : List TStmt} {pc : Nat} {a m saved h' t sig out}
      (atPC : stmts[pc]? = some a) (charged : RuntimeEntry.step n maxSteps = some m)
      (issued : Issue eval p h s ⟨stack rest,saved⟩ a h' t sig)
      (handled : handle h' m t (k ++ [.block stmts (pc+1)]) l rest sig = some out) :
      Pass eval p (active h n s (k ++ [.block stmts pc]) l rest) ⟨h',out⟩
  | top {h n s k l rest head cond body m out}
      (charged : RuntimeEntry.step n maxSteps = some m)
      (entered : handle h m s (k ++ [.loop head cond body .head]) l rest (.enter head) = some out) :
      Pass eval p (active h n s (k ++ [.loop head cond body .top]) l rest) ⟨h,out⟩
  | again {h n s k l rest head cond body out}
      (test : Cursor.flag (values h s) cond = some true)
      (entered : handle h n s (k ++ [.loop head cond body .body]) l rest (.enter body) = some out) :
      Pass eval p (active h n s (k ++ [.loop head cond body .head]) l rest) ⟨h,out⟩
  | leave {h n s k l rest head cond body}
      (test : Cursor.flag (values h s) cond = some false) :
      Pass eval p (active h n s (k ++ [.loop head cond body .head]) l rest)
        (active h n s k l rest)
  | body {h n s k l rest head cond body} :
      Pass eval p (active h n s (k ++ [.loop head cond body .body]) l rest)
        (active h n s (k ++ [.loop head cond body .top]) l rest)

variable {p : Program} {x y : World} {m : Machine}

theorem forward (ran : Pass evaluate p x y) : Move p (flip x) (flip y) := by
  cases ran with
  | block => simp [current]; exact .block
  | instruction hit charged issued handled =>
    have done := dispatch issued handled
    simp at done
    simp [current]
    exact .instruction hit charged done
  | top charged entered =>
    cases entered
    rw [current]
    simp [flip,state,pushed,flipFrame]
    exact .top charged
  | again test entered =>
    cases entered
    rw [current]
    simp [flip,state,pushed,flipFrame]
    exact .head test
  | leave test =>
    simp [current]
    exact .head test
  | body => simp [current]; exact .body

theorem reversed (ran : Move p x y) : Pass evaluate p (flip x) (flip y) := by
  have swap (h : Heap) (n : Nat) (s : File) (k : List Cursor.Cursor)
      (l : Cursor.Link) (rest : List Frame) :
      flip (Memory.active h n s k l rest) = active h n s k.reverse l (stack rest) := by
    simp [flip,Memory.active,active,state,stack,flipFrame]
  cases ran with
  | block => simp [swap]; exact .block
  | @instruction h n s k l rest stmts pc a m saved h' out hit charged executed =>
    obtain ⟨t,sig,issued,handled⟩ := split executed
    simp [swap]
    refine .instruction (t := t) (sig := sig) (saved := saved) hit charged ?_ ?_
    · rw [flipped]
      exact issued
    simpa using handled
  | top charged =>
    simp [swap]
    apply Pass.top charged
    simp [handle]
  | @head h n s k l rest head cond body b test =>
    cases b with
    | false => simp [swap]; exact .leave test
    | true =>
      simp [swap]
      apply Pass.again test
      simp [handle]
  | body => simp [swap]; exact .body

theorem one : Pass evaluate p x y ↔ Move p (flip x) (flip y) :=
  ⟨forward,fun done => by simpa only [inverse] using reversed done⟩

theorem transition :
    Storage.next p (flip x).read = some m ↔ ∃ y, Pass evaluate p x y ∧ (flip y).read = m := by
  rw [Memory.transition]
  constructor
  · rintro ⟨y,move,same⟩
    exact ⟨flip y,by simpa only [inverse] using reversed move,by rw [inverse,same]⟩
  · rintro ⟨y,go,same⟩
    exact ⟨flip y,forward go,same⟩

run_cmd do
  checkNativeProofAxioms ``forward
  checkNativeProofAxioms ``reversed
  checkNativeProofAxioms ``one
  checkNativeProofAxioms ``transition

end NativeProof.Frames.Storage.Memory.Events
