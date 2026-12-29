import FrameEventStack

/-! The statement emits a signal before the driver installs a new
    continuation or modifies the frame vector. A call prepares its
    arguments before the depth check. The return signal carries only
    its value, leaving the pending record in the active frame. -/

namespace NativeProof.Frames.Storage.Memory.Events
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

abbrev Evaluator := Heap → File → TExpr → Option Value

inductive Issue (eval : Evaluator) (p : Program) (h : Heap) (s : File) (r : Roots) :
    TStmt → Heap → File → Signal → Prop where
  | copy {o d h' t} (made : Assign r h s ⟨d,none⟩ o h' t) :
      Issue eval p h s r (.letv d (.use o)) h' t .next
  | computed {e v d old} (ran : eval h s e = some v) (dst : s[d]? = some old) :
      Issue eval p h s r (.letv d e) h (s.setIfInBounds d (.val v)) .next
  | assign {pl o h' t} (made : Assign r h s pl o h' t) :
      Issue eval p h s r (.assign pl o) h' t .next
  | bounds {o pl i size v d old}
      (index : Cursor.index (values h s) o = some i)
      (length : Cursor.length (values h s) pl = some size)
      (valid : boundsValue i size = some v) (dst : s[d]? = some old) :
      Issue eval p h s r (.bounds d o pl) h (s.setIfInBounds d (.val v)) .next
  | branch {o yes no b} (tested : Cursor.flag (values h s) o = some b) :
      Issue eval p h s r (.branch o yes no) h s (.enter (if b then yes else no))
  | loop {head o body} :
      Issue eval p h s r (.loop head o body) h s (.loop head o body)
  | call {d id args h' t xs writes f}
      (target : p id = some f) (arity : args.length = f.signature.params.length)
      (made : Bind r h s 0 args h' t xs writes) (size : xs.length ≤ f.locals.length) :
      Issue eval p h s r (.call d id args) h' t (.call (enter f xs (some ⟨d,writes⟩)))
  | ret {o : TOp} {v} (returned : o.typed (peek h s) = some v) :
      Issue eval p h s r (.ret o) h s (.ret v)

variable {p : Program} {h h' : Heap} {s t : File} {k : List Cursor.Cursor}
    {l : Cursor.Link} {rest : List Frame} {saved : List Nat} {n : Nat}
    {a : TStmt} {sig : Signal} {out : State}

theorem dispatch (issued : Issue evaluate p h s ⟨stack rest,saved⟩ a h' t sig)
    (handled : handle h' n t k l rest sig = some out) :
    Execute p h n s k.reverse l ⟨stack rest,saved⟩ a h' (state out) := by
  cases issued with
  | call target arity made size =>
    simp only [handle,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at handled
    obtain ⟨_,space,rfl⟩ := handled
    simp only [state,pushed,flipFrame]
    exact .call target arity made size (by simpa [guard,stack] using space)
  | ret returned =>
    apply Execute.ret returned
    rw [← popped]
    exact Option.map_eq_some_iff.mpr ⟨_,handled,rfl⟩
  | branch tested =>
    cases handled
    simp only [state,pushed,flipFrame,List.reverse_append,List.reverse_singleton,List.singleton_append]
    exact .branch tested
  | loop =>
    cases handled
    simp only [state,pushed,flipFrame,List.reverse_append,List.reverse_singleton,List.singleton_append]
    exact .loop
  | copy made => cases handled; rw [state,pushed]; exact .copy made
  | computed ran dst => cases handled; rw [state,pushed]; exact .computed ran dst
  | assign made => cases handled; rw [state,pushed]; exact .assign made
  | bounds index len valid dst => cases handled; rw [state,pushed]; exact .bounds index len valid dst

theorem split (executed : Execute p h n s k l ⟨rest,saved⟩ a h' out) :
    ∃ t sig, Issue evaluate p h s ⟨rest,saved⟩ a h' t sig ∧
      handle h' n t k.reverse l (stack rest) sig = some (state out) := by
  cases executed with
  | copy made => exact ⟨_,_,.copy made,by simp [handle,state,stack,flipFrame]⟩
  | computed ran dst => exact ⟨_,_,.computed ran dst,by simp [handle,state,stack,flipFrame]⟩
  | assign made => exact ⟨_,_,.assign made,by simp [handle,state,stack,flipFrame]⟩
  | bounds index len valid dst =>
    exact ⟨_,_,.bounds index len valid dst,by simp [handle,state,stack,flipFrame]⟩
  | branch tested => exact ⟨_,_,.branch tested,by simp [handle,state,stack,flipFrame]⟩
  | loop => exact ⟨_,_,.loop,by simp [handle,state,stack,flipFrame]⟩
  | call target arity made size space =>
    refine ⟨_,_,.call target arity made size,?_⟩
    simp [handle,state,stack,flipFrame,enter,guard,space]
  | @ret o v out returned restored =>
    refine ⟨_,_,.ret returned,?_⟩
    have eq := popped h n s l (stack rest) v
    rw [flipped,restored] at eq
    obtain ⟨result,ok,same⟩ := Option.map_eq_some_iff.mp eq
    rw [handle,ok,← same,twice]

run_cmd do
  checkNativeProofAxioms ``dispatch
  checkNativeProofAxioms ``split

end NativeProof.Frames.Storage.Memory.Events
