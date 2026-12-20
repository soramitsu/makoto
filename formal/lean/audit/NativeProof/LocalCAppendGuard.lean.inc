import LocalCAppendImages

/-!
The caller reads insert once, then local_guard logs its Boolean value
on the transfer stream. The return value selects the branch. The
continuation can take either allocation path, with exactly the same
retained events as the original dispatch.
-/
namespace NativeProof.LocalCAppend
open LocalCFrame (Memory Visible Byte)
open LocalCEvaluation (Policy Files Eval Event Inserts matchesFiles chain sequence)
open LocalCPrepare (Run clockAt)
open LocalCImages (Code CanOpen textOut)
open LocalCTransferLog (Clock)
open LocalCGuardLog (localGuard guardParts guardSafe)
open LocalCHash (load perform loadInserts loadEval wordLoad)
open LocalCTest (word)

variable {v : Visible} {m t : Memory} {key val : List Byte} {r : Nat}
  {f g : Files} {p : Policy} {c : Clock} {q : Code}

def dispatchIf (q : Code) (taken : Int) : Code := if taken = 0 then .stop else q

def guardInsert (c : Clock) (q : Code) (insert : Nat) :=
  chain (dispatchIf q) (localGuard c 1 (if insert = 0 then 0 else 1))

def guarded (v : Visible) (rev : Bool) (c : Clock) :=
  load v 216 8 (guardInsert c (LocalCDispatch.arguments v rev (push v)))

private theorem afterGuard {es : List Event}
    (flag : word v m 216 8 = some 1)
    (log : Eval p (localGuard c 1 1) m g 1 m f [])
    (run : Eval p (load v 216 8 fun insert => if insert = 0 then .stop else q) m f () t f es) :
    Eval p (load v 216 8 (guardInsert c q)) m g () t f es := by
  obtain ⟨pub,step,same,value⟩ := wordLoad flag
  rw [load,perform,if_pos pub] at run
  cases run with
  | access also next =>
    cases Option.some.inj (step.symm.trans also)
    simp only [same,value,if_neg (by decide : 1 ≠ 0)] at next
    exact loadEval (k := guardInsert c q) flag (LocalCLookupIO.appendEval (k := dispatchIf q) log next)

theorem guardedRun (p : Policy) (rev : Bool) (io : matchesFiles f g) (call : Call v m key val r)
    (row : word v m 6960 8 = some 1) (run : Run v p (generated v rev) m t) :
    Inserts v (generated v rev) (guarded v rev (clockAt m)) ∧
    ∃ w es, matchesFiles f w ∧ Eval p (generated v rev) m f () t f es ∧
      Eval p (guarded v rev (clockAt m)) m g () t w es := by
  have now := call.clock row
  have valid : CanOpen (clockAt m) := by
    rw [now]
    refine ⟨rfl,by simp,by simp,?_⟩
    change LocalCPrepare.count key val < 2^64
    have := call.args.bound
    omega
  have safe (x : Int) := guardSafe v p m g valid (by simp [now]) (site := 1) (x := x) (by decide)
  constructor
  · unfold generated LocalCDispatch.ordered guarded
    apply loadInserts
    intro insert
    let q := LocalCDispatch.arguments v rev (push v)
    have more : ∀ x, Inserts v (dispatchIf q x) (dispatchIf q x) := by
      intro x
      unfold dispatchIf
      split
      · exact .stop
      · exact LocalCDispatch.argsInserts rev (pushInserts v)
    unfold guardInsert
    split
    · exact sequence (k := dispatchIf q) (safe 0 (.inl rfl)).inserted more
    · exact sequence (k := dispatchIf q) (safe 1 (.inr rfl)).inserted more
  · obtain ⟨es,exec⟩ := run.exec
    let w := textOut p g (guardParts (clockAt m) 1 1)
    refine ⟨w,es,?_,exec f,afterGuard (q := LocalCDispatch.arguments v rev (push v)) call.args.flag (safe 1 (.inr rfl)).run (exec w)⟩
    intro i hi
    have ne : i ≠ 4 := by omega
    simp only [w,textOut,LocalCHex.emit,LocalCEvaluation.put,if_neg ne,io i hi]

run_cmd do
  checkNativeProofAxioms ``afterGuard
  checkNativeProofAxioms ``guardedRun

end NativeProof.LocalCAppend
