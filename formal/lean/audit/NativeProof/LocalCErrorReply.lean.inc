import LocalCReply

/-!
Refusal has set error to one and left old.tag at zero. The two calls to
stderr report the failed request and absent previous value. The four
stdout calls include the error string. The retained insert load after
printf("null") reaches the error test, bypassing all owner updates.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Memory Visible)
open LocalCEvaluation (Files Policy Eval Inserts matchesFiles)
open LocalCRecord (Code Runs text noneValue discardInserts retainSeq nullCall)
open LocalCReply (gate gateInserted gateRuns stdout attempts requests absent
  header amount previous read sent formatted)
open LocalCLookupIO (seq)
open LocalCTransferLog (Clock)
open LocalCImages (CanOpen)
open LocalCHash (load loadInserts)
open LocalCTest (word)
open LocalStdioForward (Piece)
open LocalCPrint (Allowed limit)

def errorStatus (request grant : Nat) : List Piece :=
  [.text (text ",\"request\":"), .decimal request, .text (text ",\"grant\":"), .decimal grant,
    .text (text ",\"error\":"), .text (text "true"), .text (text ",\"previous\":")]

def errorText : List Piece :=
  [.text (text "],\"reply\":\""), .text (text "error"), .text (text "\",\"previous\":")]

def errorReport (v : Visible) (audit rev : Bool) :=
  let submit := fun n id => LocalCRecord.print audit (errorStatus n id)
  if rev then
    load v 7040 8 fun id => load v 7032 8 fun n => submit n id
  else
    load v 7032 8 fun n => load v 7040 8 fun id => submit n id

def skipOwner (v : Visible) (error : Nat) : Code :=
  load v 216 8 fun insert => if insert = 0 then .done () else
    if error = 0 then .stop else .done ()

def errorLine (v : Visible) (audit : Bool) (c : Clock) : Code :=
  seq (load v 7032 8 fun n => stdout audit (attempts n))
    (seq (requests v audit) (seq (stdout audit errorText)
      (load v 224 4 fun hit => gate audit c 11 (hit != 0)
        (seq (stdout audit absent) (skipOwner v 1)))))

def errorOrder (v : Visible) (audit rev : Bool) (c : Clock) :=
  seq (errorReport v audit rev) (seq (noneValue audit)
    (load v 216 8 fun insert => gate audit c 10 (insert == 0) (errorLine v audit c)))

def errorReply (v : Visible) (audit : Bool) (c : Clock) := errorOrder v audit false c

variable {v : Visible} {m : Memory} {c : Clock} {f g : Files}

theorem errorReported (m : Memory) :
    Runs m (LocalCRecord.print false (errorStatus 48 0))
      (LocalCRecord.print true (errorStatus 48 0)) := by
  apply LocalCRecord.printed
  · intro x hx
    simp only [errorStatus,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Allowed,text]
  · simp [limit,errorStatus,LocalCPrint.width,text]

theorem errorSent (m : Memory) :
    Runs m (stdout false errorText) (stdout true errorText) := by
  apply formatted
  · intro x hx
    simp only [errorText,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [Allowed,text]
  · simp [limit,errorText,LocalCPrint.width,text]

theorem skipInserted (v : Visible) : Inserts v (skipOwner v 1) (skipOwner v 1) := by
  unfold skipOwner
  apply loadInserts
  intro insert
  split <;> exact .done

theorem skippedOwner (flag : word v m 216 8 = some 1) :
    Runs m (skipOwner v 1) (skipOwner v 1) := by
  unfold skipOwner
  apply read flag
  intro p f g io
  exact ⟨f,g,[],.done,.done,io,rfl⟩

theorem lineInserts (v : Visible) (live : CanOpen c) (row : c.row ≤ 35) :
    Inserts v (errorLine v false c) (errorLine v true c) := by
  apply retainSeq (loadInserts fun _ => sent _)
  apply retainSeq
  · apply loadInserts
    intro test
    split
    · exact .done
    · exact loadInserts fun _ => sent _
  · apply retainSeq (sent _)
    apply loadInserts
    intro hit
    exact gateInserted live row (by decide) _ (retainSeq (sent _) (skipInserted v))

theorem errorInserted (v : Visible) (rev : Bool) (live : CanOpen c) (row : c.row ≤ 35) :
    Inserts v (errorOrder v false rev c) (errorOrder v true rev c) := by
  apply retainSeq
  · cases rev <;> simp only [errorReport,Bool.false_eq_true,if_true,if_false]
    all_goals
      apply loadInserts
      intro _
      apply loadInserts
      intro _
      exact discardInserts _ _ _
  · apply retainSeq (discardInserts _ _ _)
    apply loadInserts
    intro insert
    exact gateInserted live row (by decide) _ (lineInserts v live row)

theorem errorOutput (live : CanOpen c) (row : c.row ≤ 35)
    (send : word v m 7032 8 = some 48)
    (flag : word v m 216 8 = some 1) (miss : word v m 224 4 = some 0) :
    Runs m (errorLine v false c) (errorLine v true c) := by
  apply Runs.seq
  · apply read send
    exact header _
  apply Runs.seq
  · apply read send
    simp only [if_neg (by decide : 48 ≠ 0)]
    apply read send
    exact amount _
  apply Runs.seq (errorSent m)
  apply read miss
  exact gateRuns live row (by decide) ((previous m).seq (skippedOwner flag))

theorem errorRun (rev : Bool) (live : CanOpen c) (row : c.row ≤ 35)
    (send : word v m 7032 8 = some 48) (bucket : word v m 7040 8 = some 0)
    (flag : word v m 216 8 = some 1) (miss : word v m 224 4 = some 0) :
    Runs m (errorOrder v false rev c) (errorOrder v true rev c) := by
  apply Runs.seq
  · cases rev
    · unfold errorReport
      simp only [Bool.false_eq_true,if_false]
      apply read send
      apply read bucket
      exact errorReported m
    · unfold errorReport
      simp only [if_true]
      apply read bucket
      apply read send
      exact errorReported m
  apply Runs.seq (nullCall m)
  apply read flag
  exact gateRuns live row (by decide) (errorOutput live row send flag miss)

theorem replied (p : Policy) (live : CanOpen c) (row : c.row ≤ 35) (io : matchesFiles f g)
    (send : word v m 7032 8 = some 48) (bucket : word v m 7040 8 = some 0)
    (flag : word v m 216 8 = some 1) (miss : word v m 224 4 = some 0) :
    Inserts v (errorReply v false c) (errorReply v true c) ∧
    ∃ r w es, Eval p (errorReply v false c) m f () m r es ∧
      Eval p (errorReply v true c) m g () m w es ∧ matchesFiles r w := by
  obtain ⟨_,_,_,raw,seen,same,_⟩ := errorRun false live row send bucket flag miss p f g io
  exact ⟨errorInserted v false live row,_,_,_,raw,seen,same⟩

run_cmd do
  checkNativeProofAxioms ``errorReported
  checkNativeProofAxioms ``errorSent
  checkNativeProofAxioms ``skipInserted
  checkNativeProofAxioms ``skippedOwner
  checkNativeProofAxioms ``lineInserts
  checkNativeProofAxioms ``errorInserted
  checkNativeProofAxioms ``errorOutput
  checkNativeProofAxioms ``errorRun
  checkNativeProofAxioms ``replied

end NativeProof.LocalCCleanup
