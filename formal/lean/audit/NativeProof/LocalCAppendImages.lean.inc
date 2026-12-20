import LocalCAppendReadable

/-!
Caller observations immediately before the insert branch and after the
generated call. Clocks are read from the corresponding program states.
The three return guards specialize to a successful call with no old
value. The end image follows the write that clears inside.
-/
namespace NativeProof.LocalCAppend
open LocalCFrame (Visible Memory Byte)
open LocalCPrepare (clockAt count)
open LocalCEvaluation (Policy Files matchesFiles chain sequence necessary)
open LocalCImages (Certified CanOpen Code image sample imageSafe sampleSafe imageOut textOut)
open LocalCGuardLog (guardSafe localGuard)
open LocalCLookupIO (seq seqSafe appendEval)
open LocalCTransferLog (Clock)
open LocalCBucketEnd (initializedWord)
open LocalCTest (word)

variable {v : Visible} {s u t w : Memory} {p : Policy} {f g : Files}
  {key val : List Byte} {r : Nat} {c : Clock} {site : Nat} {taken : Int}

def inputs (c : Clock) :=
  seq (image c 66 64) (seq (sample c 1 24 24) (sample c 2 7008 24))

def expect (c : Clock) (site : Nat) (taken : Int) : Code :=
  chain (fun x => if x = taken then .done () else .stop) (localGuard c site taken)

def optional (c : Clock) :=
  seq (expect c 7 0) (seq (expect c 8 1) (expect c 9 0))

def output (c : Clock) := image c 69 64

private theorem emit {xs} (io : matchesFiles f g) : matchesFiles f (LocalCHex.emit p g xs) := by
  intro i hi
  simpa only [LocalCHex.emit,LocalCEvaluation.put,if_neg (show i ≠ 4 by omega)] using io i hi

private theorem keep {ps a n} (io : matchesFiles f g) :
    matchesFiles f (imageOut p s g ps a n) := emit (emit (emit io))

theorem Call.clock (call : Call v s key val r) (row : word v s 6960 8 = some 1) :
    clockAt s = ⟨1,count key val,true,false⟩ := by
  unfold clockAt
  rw [(initializedWord row).2,(initializedWord call.args.counts.tick).2,
    (initializedWord call.active).2]
  rfl

theorem inputImages (p : Policy) (io : matchesFiles f g) (call : Call v s key val r)
    (row : word v s 6960 8 = some 1) :
    ∃ h, matchesFiles f h ∧ Certified v p s g (inputs (clockAt s)) h := by
  rw [call.clock row]
  have bound := call.args.bound
  have live : CanOpen ⟨1,count key val,true,false⟩ :=
    ⟨rfl,by simp,by simp,by change count key val < 2^64; omega⟩
  refine ⟨_,?_,seqSafe (imageSafe v p g live 66 (by decide) (by decide)
    (LocalCTableInit.zeroReadable call.args.table)) (seqSafe
    (sampleSafe v p _ live (site := 1) (by simp) (by decide) (by decide) (by decide)
      (.inl rfl) call.args.left.live)
    (sampleSafe v p _ live (site := 2) (by simp) (by decide) (by decide) (by decide)
      (.inl rfl) call.args.right.live))⟩
  exact keep (keep (keep io))

theorem expectSafe (v : Visible) (p : Policy) (m : Memory) (g : Files)
    (live : CanOpen c) (row : c.row ≤ 35) (num : site < 2^32)
    (truth : taken = 0 ∨ taken = 1) :
    Certified v p m g (expect c site taken) (textOut p g (LocalCGuardLog.guardParts c site taken)) := by
  have guard := guardSafe v p m g live row num truth
  let k : Int → Code := fun x => if x = taken then .done () else .stop
  have add := sequence (k := k) (l := k) guard.inserted (by
    intro x
    dsimp only [k]
    split
    · exact .done
    · exact .stop)
  have yes : k taken = .done () := if_pos rfl
  rw [chain,yes] at add
  have run := appendEval (k := k) (x := ()) (u := m) (es := [])
    (h := textOut p g (LocalCGuardLog.guardParts c site taken)) guard.run (by rw [yes];exact .done)
  exact ⟨add,necessary add run,run⟩

theorem Sent.beforeReset (sent : Sent v s u t w key val r) (row : word v s 6960 8 = some 1) :
    clockAt t = ⟨1,count key val+1,true,false⟩ := by
  have current := (persistCounters sent.call sent.added.allocation sent.added.stable).1.trans row
  have facts := sent.added.details sent.call
  have unchanged : LocalCPrepare.Same s t 880 4 := by
    have bounds := targetBound key
    intro j hj
    rw [sent.added.child.frame]
    · apply sent.added.allocation.frame
      · unfold LocalCPrepare.Untouched LocalCPrepare.block LocalCPrepare.event
        omega
      all_goals omega
    all_goals simp only [LocalCFrame.inside] <;> omega
  unfold clockAt
  rw [(initializedWord current).2,(initializedWord facts.counts.tick).2,
    (initializedWord (unchanged.wordAt sent.call.active)).2]
  rfl

theorem returnGuards (p : Policy) (io : matchesFiles f g) (sent : Sent v s u t w key val r)
    (row : word v s 6960 8 = some 1) :
    ∃ h, matchesFiles f h ∧ Certified v p t g (optional (clockAt t)) h := by
  rw [sent.beforeReset row]
  have bound := sent.call.args.bound
  have openOK : CanOpen ⟨1,count key val+1,true,false⟩ :=
    ⟨rfl,by simp,by simp,by change count key val+1 < 2^64; omega⟩
  refine ⟨_,?_,seqSafe (expectSafe v p t g openOK (by simp) (site := 7) (taken := 0)
    (by decide) (.inl rfl)) (seqSafe
    (expectSafe v p t _ openOK (by simp) (site := 8) (taken := 1) (by decide) (.inr rfl))
    (expectSafe v p t _ openOK (by simp) (site := 9) (taken := 0) (by decide) (.inl rfl)))⟩
  exact emit (emit (emit (emit (emit (emit io)))))

theorem resultImage (p : Policy) (io : matchesFiles f g) (sent : Sent v s u t w key val r)
    (row : word v s 6960 8 = some 1) :
    ∃ h, matchesFiles f h ∧ Certified v p w g (output (clockAt w)) h := by
  rw [sent.clock row]
  have bound := sent.call.args.bound
  have live : CanOpen ⟨1,count key val+1,false,false⟩ :=
    ⟨rfl,by simp,by simp,by change count key val+1 < 2^64; omega⟩
  exact ⟨_,keep io,imageSafe v p g live 69 (by decide) (by decide) sent.readable⟩

run_cmd do
  checkNativeProofAxioms ``Call.clock
  checkNativeProofAxioms ``inputImages
  checkNativeProofAxioms ``expectSafe
  checkNativeProofAxioms ``Sent.beforeReset
  checkNativeProofAxioms ``returnGuards
  checkNativeProofAxioms ``resultImage

end NativeProof.LocalCAppend
