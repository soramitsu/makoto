import FrameReceiptInput

/-! Fixing the package fixes even the grouping of the callbacks by
    receipt. An external trace cannot shift a request into another
    receipt, change a weight dropped at transport, or mutate a word. -/

namespace Makoto.S1.ScalarHost.Intake
open NativeProof RuntimeRefinement HostMatrixSource EvidenceReplay EvidenceSource
open Bridge CoreVC CoreVC.Native CoreVC.Native.Published Windows
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

private theorem injective {xs ys : List Invocation}
    (same : xs.map Invocation.dispatch = ys.map Invocation.dispatch) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using same.symm
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rcases x with ⟨c,w,n⟩
      rcases y with ⟨d,v,m⟩
      simp only [List.map_cons,Invocation.dispatch,List.cons.injEq,Dispatch.invoke.injEq] at same
      obtain ⟨⟨rfl,rfl,rfl⟩,rest⟩ := same
      exact congrArg _ (ih rest)

variable {base : Bytes} {suggest : Suggest} {g : Goal} {r : Receipt} {o q : Record}
    {gs : List Goal} {rs : List Receipt} {os other : List Record}

theorem sameReceipt (baseWidth : base.length = 32) (goalWidth : r.digest.length = 32)
    (first : check suggest base g r o = some ()) (second : check suggest base g r q = some ()) :
    o = q := by
  obtain ⟨id,read,_,_,_,ready,projected⟩ := individual baseWidth goalWidth first
  obtain ⟨name,parsed,_,_,_,planned,transported⟩ := individual baseWidth goalWidth second
  have eqId := id.trans name.symm
  have eqWeights : o.weights = q.weights := congrArg Cert.weights (Option.some.inj (read.symm.trans parsed))
  cases Option.some.inj (ready.symm.trans planned)
  have eqArgs := injective (projected.symm.trans transported)
  cases o
  cases q
  cases eqId
  cases eqWeights
  cases eqArgs
  rfl

theorem sameSeries (baseWidth : base.length = 32) (all : ∀ r ∈ rs, r.digest.length = 32)
    (a : compareAll suggest base gs rs os = some ())
    (b : compareAll suggest base gs rs other = some ()) : os = other := by
  induction gs generalizing rs os other with
  | nil => cases rs <;> cases os <;> cases other <;> first | rfl | cases a <;> cases b
  | cons g gs ih =>
    cases rs with
    | nil => cases a
    | cons r rs =>
      cases os with
      | nil => cases a
      | cons o os =>
        cases other with
        | nil => cases b
        | cons q qs =>
          simp only [compareAll,Option.bind_eq_bind,Option.bind_eq_some_iff] at a b
          obtain ⟨⟨⟩,one,after⟩ := a
          obtain ⟨⟨⟩,two,rest⟩ := b
          cases sameReceipt baseWidth (all _ List.mem_cons_self) one two
          rw [ih (fun r h => all r (List.mem_cons_of_mem _ h)) after rest]

variable {route : Route} {prelude : Bytes} {x : Package}

theorem exactInput (a : compare route prelude x os = some ())
    (b : compare route prelude x other = some ()) : os = other := by
  obtain ⟨_,checked,first⟩ := Option.bind_eq_some_iff.mp a
  obtain ⟨_,inspected,second⟩ := Option.bind_eq_some_iff.mp b
  cases Option.some.inj (checked.symm.trans inspected)
  exact sameSeries (widths checked).1 (widths checked).2 first second

/-- Equality holds for any ordered effectful traversal, including one
    that stops at the first error or carries state between calls. -/
theorem callbacks {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (callback : Dispatch → m α) (seen : compare route prelude x os = some ()) :
    ∃ qs, Execution.prepare route prelude x = some qs ∧
      qs.mapM (callback ∘ issued) = (arguments os).mapM callback := by
  obtain ⟨qs,prepared,projected⟩ := complete seen
  exact ⟨_,prepared,by rw [← projected,List.mapM_map]⟩

run_cmd do
  checkNativeProofAxioms ``exactInput
  checkNativeProofAxioms ``callbacks

end Makoto.S1.ScalarHost.Intake
