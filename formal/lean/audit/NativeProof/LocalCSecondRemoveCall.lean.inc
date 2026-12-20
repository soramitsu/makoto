import LocalCSecondRemoveHash
import LocalCReply
import LocalCCleanupReturn

/-!
The missed removal borrows the key. No request or allocation occurs.
After old receives the absent result, the caller checks the growth
flag twice. Neither short circuit reads next_cap or refused_at.
-/
namespace NativeProof.LocalCSecond.Remove
open LocalCFrame (Memory Visible Byte)
open LocalCPrepare (Run Answer)
open LocalCEvaluation (Policy Inserts)
open LocalCImages (CanOpen Code)
open LocalCGuardLog (guardSafe)
open LocalCTest (word)
open LocalCReply (absentBranch gate gateInserted)
open LocalCCleanup (Paired keepText)
open LocalCHash (load loadInserts loadEval)
open LocalCLookupIO (seq appendEval)
open LocalCTransferLog (Clock)

def branch (v : Visible) (audit : Bool) (c : Clock) :=
  load v 216 8 fun flag => gate audit c 1 (flag != 0) (generated v)

def checks (v : Visible) : Code :=
  seq (load v 7032 8 fun req =>
    load v 228 4 fun grow => if grow = 0 ∧ req = 0 then .done () else .stop)
    (seq (load v 228 4 fun grow => if grow = 0 then .done () else .stop)
      (LocalCAppend.oldTag v 0))

variable {v : Visible} {m : Memory} {key : List Byte} {c : Clock}

theorem dispatched (p : Policy) (live : CanOpen c) (row : c.row ≤ 35)
    (flag : word v m 216 8 = some 0) (run : Run v p (generated v) m m) :
    Paired v p m m (branch v false c) (branch v true c) := by
  constructor
  · apply loadInserts
    intro x
    exact gateInserted live row (by decide) (x != 0) run.added
  intro f g io
  have log := guardSafe v p m g live row (site := 1) (x := 0) (by decide) (.inl rfl)
  obtain ⟨es,exec⟩ := run.exec
  refine ⟨_,LocalCHash.readEvent m 216 8 :: es,keepText (p := p) (ps := LocalCGuardLog.guardParts c 1 0) io,?_,?_⟩
  · exact loadEval (k := fun x => gate false c 1 (x != 0) (generated v)) flag (exec f)
  · apply loadEval flag
    exact appendEval (k := absentBranch (generated v)) log.run (exec _)

theorem verified (p : Policy) (answer : Answer v m key 0 0 0)
    (req : word v m 7032 8 = some 0) : Run v p (checks v) m m := by
  unfold checks
  refine Run.thenDo (u := m) ?_ (Run.thenDo (u := m) ?_ ?_)
  · apply Run.read req
    · intro n
      apply loadInserts
      intro grow
      split
      · exact .done
      · exact .stop
    apply Run.read answer.growth
    · intro x
      split
      · exact .done
      · exact .stop
    exact Run.skip
  · apply Run.read answer.growth
    · intro x
      split
      · exact .done
      · exact .stop
    exact Run.skip
  · apply Run.read answer.found
    · intro x
      split
      · exact .done
      · exact .stop
    exact Run.skip

run_cmd do
  checkNativeProofAxioms ``dispatched
  checkNativeProofAxioms ``verified

end NativeProof.LocalCSecond.Remove
