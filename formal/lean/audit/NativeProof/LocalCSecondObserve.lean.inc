import LocalCSecondImages
import LocalCAppendObserve

/-!
Derive the observed caller prefix from the second input state. The
live clock counts grants on this row independently of the serial.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Memory Visible Byte)
open LocalCEvaluation (Policy Files Eval Event Inserts matchesFiles chain sequence)
open LocalCPrepare (Run clockAt)
open LocalCImages (Code CanOpen textOut)
open LocalCTransferLog (Clock)
open LocalCGuardLog (localGuard guardParts guardSafe)
open LocalCHash (load perform loadInserts loadEval wordLoad)
open LocalCTest (word)
open LocalCAppend (dispatchIf guardInsert guarded generated push pushInserts inputs)
open LocalCHash (joinInserts)
open LocalCLookupIO (seq prefixInserts prefixEval)
open LocalCPrepare (Command count)

variable {v : Visible} {m t : Memory} {a b base : Nat} {cmd : Command}
  {f g : Files} {p : Policy} {c : Clock} {q : Code}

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

theorem guardedRun (p : Policy) (rev : Bool) (io : matchesFiles f g) (call : Call v m base a b cmd)
    (ins : cmd.insert = 1) (run : Run v p (generated v rev) m t) :
    Inserts v (generated v rev) (guarded v rev (clockAt m)) ∧
    ∃ w es, matchesFiles f w ∧ Eval p (generated v rev) m f () t f es ∧
      Eval p (guarded v rev (clockAt m)) m g () t w es := by
  have now := call.clock
  have flag := call.flag
  rw [ins] at flag
  have valid : CanOpen (clockAt m) := by
    rw [now]
    refine ⟨rfl,by simp,by simp,?_⟩
    change count cmd.key cmd.val < 2^64
    have := limit cmd.key cmd.val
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
    refine ⟨w,es,?_,exec f,afterGuard (q := LocalCDispatch.arguments v rev (push v)) flag (safe 1 (.inr rfl)).run (exec w)⟩
    intro i hi
    have ne : i ≠ 4 := by omega
    simp only [w,textOut,LocalCHex.emit,LocalCEvaluation.put,if_neg ne,io i hi]

def watched (v : Visible) (rev : Bool) (n : Nat) :=
  let first := Clock.mk 2 n true false
  seq (inputs first) (guarded v rev first)

theorem observedBody (p : Policy) (rev : Bool) (io : matchesFiles f g)
    (call : Call v m base a b cmd) (ins : cmd.insert = 1)
    (run : Run v p (generated v rev) m t) :
    Inserts v (generated v rev) (watched v rev (count cmd.key cmd.val)) ∧
    ∃ h es, matchesFiles f h ∧ Eval p (generated v rev) m f () t f es ∧
      Eval p (watched v rev (count cmd.key cmd.val)) m g () t h es := by
  obtain ⟨w,files,initial⟩ := inputImages p io call
  obtain ⟨add,h,_,same,left,right⟩ := guardedRun p rev files call ins run
  rw [call.clock] at initial add right
  exact ⟨prefixInserts initial.inserted add,h,_,same,left,prefixEval initial right⟩

run_cmd do
  checkNativeProofAxioms ``afterGuard
  checkNativeProofAxioms ``guardedRun
  checkNativeProofAxioms ``observedBody

end NativeProof.LocalCSecond
