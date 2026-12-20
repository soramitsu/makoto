import LocalCAppendGuard

/-!
The C caller observes the input descriptors and the table, branches
on the insert guard, observes the return guards and finally records
the new table. The generated body between these boundaries retains
its ordinary accesses. Its internal observer edits are separate work.
-/
namespace NativeProof.LocalCAppend
open LocalCFrame (Visible Memory Byte)
open LocalCPrepare (Run count)
open LocalCEvaluation (Policy Eval Files Inserts matchesFiles)
open LocalCLookupIO (seq prefixInserts prefixEval)
open LocalCHash (joinInserts joinEval)
open LocalCTest (word)

variable {v : Visible} {m s u t w : Memory} {f g : Files} {key val : List Byte} {r : Nat}

def watchedBody (v : Visible) (rev : Bool) (n : Nat) :=
  let first := LocalCTransferLog.Clock.mk 1 n true false
  seq (inputs first) (guarded v rev first)

theorem observedBody (p : Policy) (rev : Bool) (io : matchesFiles f g)
    (call : Call v s key val r) (row : word v s 6960 8 = some 1)
    (run : Run v p (generated v rev) s t) :
    Inserts v (generated v rev) (watchedBody v rev (count key val)) ∧
    ∃ h es, matchesFiles f h ∧ Eval p (generated v rev) s f () t f es ∧
      Eval p (watchedBody v rev (count key val)) s g () t h es := by
  obtain ⟨b,files,initial⟩ := inputImages p io call row
  obtain ⟨add,h,_,same,left,right⟩ := guardedRun p rev files call row run
  rw [call.clock row] at initial add right
  exact ⟨prefixInserts initial.inserted add,h,_,same,left,prefixEval initial right⟩

def watched (v : Visible) (rev : Bool) (n : Nat) :=
  seq (setup v) (seq (watchedBody v rev n)
    (seq (optional ⟨1,n+1,true,false⟩) (seq (LocalCInput.put v 880 [0,0,0,0])
      (seq (output ⟨1,n+1,false,false⟩) (checks v)))))

theorem observedCall (p : Policy) (rev : Bool) (io : matchesFiles f g)
    (sent : Sent v s u t w key val r) (row : word v s 6960 8 = some 1)
    (begin : Run v p (setup v) m s) (run : Run v p (generated v rev) s t)
    (reset : Run v p (LocalCInput.put v 880 [0,0,0,0]) t w)
    (post : Run v p (checks v) w w) :
    Inserts v (execute v rev) (watched v rev (count key val)) ∧
    ∃ h es, matchesFiles f h ∧ Eval p (execute v rev) m f () w f es ∧
      Eval p (watched v rev (count key val)) m g () w h es := by
  obtain ⟨add,d,_,same,left,right⟩ := observedBody p rev io sent.call row run
  obtain ⟨e,kept,guards⟩ := returnGuards p same sent row
  obtain ⟨h,result,final⟩ := resultImage p kept sent row
  rw [sent.beforeReset row] at guards
  rw [sent.clock row] at final
  obtain ⟨_,start⟩ := begin.exec
  obtain ⟨_,clear⟩ := reset.exec
  obtain ⟨_,finishRun⟩ := post.exec
  have inserted := joinInserts begin.added
    (joinInserts add (prefixInserts guards.inserted
      (joinInserts reset.added (prefixInserts final.inserted post.added))))
  have raw := joinEval (start f) (joinEval left (joinEval (clear f) (finishRun f)))
  have measured := joinEval (start g) (joinEval right
    (prefixEval guards (joinEval (clear e) (prefixEval final (finishRun h)))))
  exact ⟨inserted,h,_,result,raw,measured⟩

run_cmd do
  checkNativeProofAxioms ``observedBody
  checkNativeProofAxioms ``observedCall

end NativeProof.LocalCAppend
