import LocalCReplyPrint
import LocalCHashReads

/-!
After CHECK(old.tag == hit) on a successful first insertion, error and
old.tag are both zero by value. The request is read once in record_reply,
once for attempts, once for the conditional and again for its printf.
Evaluate the two arguments of the first fprintf in either order. The
guards at sites 10 and 11 consume the retained insert and hit reads.
The success continuation stops before if (insert && !error).
-/
namespace NativeProof.LocalCReply
open LocalCFrame (Memory Visible)
open LocalCEvaluation (Files Policy Eval Inserts matchesFiles)
open LocalCRecord (Code Runs number noneValue discardInserts retainSeq nullCall)
open LocalCLookupIO (seq appendEval)
open LocalCTransferLog (Clock)
open LocalCGuardLog (localGuard guardSafe)
open LocalCImages (CanOpen textOut)
open LocalCEvaluation (chain sequence)
open LocalCHash (load loadInserts loadEval)
open LocalCTest (word)

def report (v : Visible) (audit rev : Bool) :=
  let submit := fun n id => LocalCRecord.print audit (status n id)
  if rev then
    load v 7040 8 fun id => load v 7032 8 fun n => submit n id
  else
    load v 7032 8 fun n => load v 7040 8 fun id => submit n id

def requests (v : Visible) (audit : Bool) :=
  load v 7032 8 fun test => if test = 0 then .done () else
    load v 7032 8 fun n => stdout audit (number n)

def absentBranch (q : Code) (x : Int) : Code := if x = 0 then q else .stop

def gate (audit : Bool) (c : Clock) (site : Nat) (test : Bool) (q : Code) :=
  let taken : Int := if test then 1 else 0
  if audit then chain (absentBranch q) (localGuard c site taken)
  else absentBranch q taken

theorem gateInserted {v : Visible} {c : Clock} {site : Nat} {a b : Code}
    (live : CanOpen c) (row : c.row ≤ 35) (num : site < 2^32) (test : Bool)
    (add : Inserts v a b) :
    Inserts v (gate false c site test a) (gate true c site test b) := by
  let x : Int := if test then 1 else 0
  have truth : x = 0 ∨ x = 1 := by cases test <;> simp [x]
  have safe := guardSafe v (fun _ => 0) (fun _ => .freed) LocalStdioEffects.initial
    live row num truth
  have rest : ∀ y, Inserts v (absentBranch a y) (absentBranch b y) := by
    intro y
    by_cases zero : y = 0
    · simpa only [absentBranch,if_pos zero] using add
    · simp only [absentBranch,if_neg zero]
      exact .stop
  exact sequence (k := absentBranch a) (l := absentBranch b) safe.inserted rest

theorem gateRuns {m : Memory} {c : Clock} {site : Nat} {a b : Code}
    (live : CanOpen c) (row : c.row ≤ 35) (num : site < 2^32) (next : Runs m a b) :
    Runs m (gate false c site false a) (gate true c site false b) := by
  intro p f g io
  let log := textOut p g (LocalCGuardLog.guardParts c site 0)
  have keep : matchesFiles f log := by
    intro i hi
    have ne : i ≠ 4 := by omega
    simp only [log,textOut,LocalCHex.emit,LocalCEvaluation.put,if_neg ne,io i hi]
  have safe := guardSafe (fun _ => true) p m g live row num (x := 0) (.inl rfl)
  obtain ⟨r,w,_,raw,seen,same,unchanged⟩ := next p f log keep
  exact ⟨r,w,_,raw,appendEval (k := absentBranch b) safe.run seen,same,unchanged⟩

def line (v : Visible) (audit : Bool) (c : Clock) : Code :=
  seq (load v 7032 8 fun n => stdout audit (attempts n))
    (seq (requests v audit) (seq (stdout audit reply)
      (load v 224 4 fun hit => gate audit c 11 (hit != 0) (stdout audit absent))))

def ordered (v : Visible) (audit rev : Bool) (c : Clock) :=
  seq (report v audit rev) (seq (noneValue audit)
    (load v 216 8 fun insert => gate audit c 10 (insert == 0) (line v audit c)))

def program (v : Visible) (audit : Bool) (c : Clock) := ordered v audit false c

variable {v : Visible} {m : Memory} {c : Clock} {f g : Files} {i a n x : Nat} {k l : Nat → Code}

theorem read (got : word v m a n = some x) (next : Runs m (k x) (l x)) :
    Runs m (load v a n k) (load v a n l) := by
  intro p f g io
  obtain ⟨r,w,_,left,right,same,keep⟩ := next p f g io
  exact ⟨r,w,_,loadEval got left,loadEval got right,same,keep⟩

theorem lineInserted (v : Visible) (live : CanOpen c) (row : c.row ≤ 35) :
    Inserts v (line v false c) (line v true c) := by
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
    exact gateInserted live row (by decide) _ (sent _)

theorem inserted (v : Visible) (rev : Bool) (live : CanOpen c) (row : c.row ≤ 35) :
    Inserts v (ordered v false rev c) (ordered v true rev c) := by
  apply retainSeq
  · cases rev <;> simp only [report,Bool.false_eq_true,if_true,if_false]
    all_goals
      apply loadInserts
      intro _
      apply loadInserts
      intro _
      exact discardInserts _ _ _
  · apply retainSeq (discardInserts _ _ _)
    apply loadInserts
    intro insert
    exact gateInserted live row (by decide) _ (lineInserted v live row)

theorem output (live : CanOpen c) (row : c.row ≤ 35)
    (send : word v m 7032 8 = some 48) (miss : word v m 224 4 = some 0) :
    Runs m (line v false c) (line v true c) := by
  apply Runs.seq
  · apply read send
    exact header _
  apply Runs.seq
  · apply read send
    simp only [if_neg (by decide : 48 ≠ 0)]
    apply read send
    exact amount _
  apply Runs.seq (result _)
  apply read miss
  exact gateRuns live row (by decide) (previous _)

theorem run (rev : Bool) (live : CanOpen c) (row : c.row ≤ 35)
    (send : word v m 7032 8 = some 48)
    (bucket : word v m 7040 8 = some (i+1)) (bound : i ≤ 2)
    (flag : word v m 216 8 = some 1) (miss : word v m 224 4 = some 0) :
    Runs m (ordered v false rev c) (ordered v true rev c) := by
  apply Runs.seq
  · cases rev
    · unfold report
      simp only [Bool.false_eq_true,if_false]
      apply read send
      apply read bucket
      exact reported bound
    · unfold report
      simp only [if_true]
      apply read bucket
      apply read send
      exact reported bound
  apply Runs.seq (nullCall m)
  apply read flag
  exact gateRuns live row (by decide) (output live row send miss)

theorem checked (p : Policy) (live : CanOpen c) (row : c.row ≤ 35) (io : matchesFiles f g) (send : word v m 7032 8 = some 48)
    (bucket : word v m 7040 8 = some (i+1)) (bound : i ≤ 2)
    (flag : word v m 216 8 = some 1) (miss : word v m 224 4 = some 0) :
    Inserts v (program v false c) (program v true c) ∧
    ∃ r w es, Eval p (program v false c) m f () m r es ∧
      Eval p (program v true c) m g () m w es ∧ matchesFiles r w := by
  obtain ⟨_,_,_,raw,seen,same,_⟩ := run false live row send bucket bound flag miss p f g io
  exact ⟨inserted v false live row,_,_,_,raw,seen,same⟩

run_cmd do
  checkNativeProofAxioms ``gateInserted
  checkNativeProofAxioms ``gateRuns
  checkNativeProofAxioms ``read
  checkNativeProofAxioms ``lineInserted
  checkNativeProofAxioms ``inserted
  checkNativeProofAxioms ``output
  checkNativeProofAxioms ``run
  checkNativeProofAxioms ``checked

end NativeProof.LocalCReply
