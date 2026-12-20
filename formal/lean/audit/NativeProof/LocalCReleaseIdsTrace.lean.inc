import LocalCRecordTailPrint
import LocalCSnapshotIO
import LocalCHashBucket

/-!
A read-only pair of executions with a specified list of public events.
The payload report uses both scalar loads and by-value struct loads.
Retain each stdio operation separately, including the return observed
by the caller before it is discarded.
-/
namespace NativeProof.LocalCReleaseIds
open LocalCFrame (Memory Visible Byte)
open LocalCMove (Public Readable)
open LocalCEvaluation (Event Policy Files Eval matchesFiles)
open LocalCLookupIO (seq appendEval)
open LocalCRecord (Code Runs discard text)
open LocalCPrint (Returns output forwarding)
open LocalStdioForward (Call Answer)
open LocalCSnapshotIO (char puts)
open LocalCRecordTail (pair pairFits)
open LocalCHash (perform load readEffect readEvent loadEval joinEval)
open LocalCTest (word)

def Trace (m : Memory) (a b : Code) (es : List Event) :=
  ∀ (p : Policy) (f g : Files), matchesFiles f g →
    ∃ r w, Eval p a m f () m r es ∧ Eval p b m g () m w es ∧ matchesFiles r w ∧ w 5 = g 5

def charEvent (c : Nat) := Event.output 3 (.putc c) (.value ((c : Int) % 256).toNat)
def textEvent (s : String) := Event.output 3 (.puts (text s)) .success
def idEvent (first : Bool) (id : Nat) :=
  Event.output 3 (.formatted (pair first id)) (.value (output (pair first id)).length)

variable {m : Memory} {v : Visible} {es ns : List Event} {a b q r : Code}
  {addr n x : Nat}

theorem Trace.runs (h : Trace m a b es) : Runs m a b := by
  intro p f g io
  obtain ⟨u,w,both⟩ := h p f g io
  exact ⟨u,w,es,both⟩

theorem Trace.done : Trace m (.done ()) (.done ()) [] :=
  fun _ f g io => ⟨f,g,.done,.done,io,rfl⟩

theorem Trace.thenDo (left : Trace m a b es) (right : Trace m q r ns) :
    Trace m (seq a q) (seq b r) (es ++ ns) := by
  intro p f g io
  obtain ⟨u,w,pre,obs,same,keep⟩ := left p f g io
  obtain ⟨t,h,raw,post,out,next⟩ := right p u w same
  exact ⟨t,h,joinEval pre raw,joinEval obs post,out,next.trans keep⟩

theorem Trace.read {k l : Nat → Code} (got : word v m addr n = some x)
    (next : Trace m (k x) (l x) es) :
    Trace m (load v addr n k) (load v addr n l) (readEvent m addr n :: es) := by
  intro p f g io
  obtain ⟨t,h,raw,obs,out,keep⟩ := next p f g io
  exact ⟨t,h,loadEval got raw,loadEval got obs,out,keep⟩

theorem Trace.fetch {k l : List Byte → Code} (pub : Public v addr n) (live : Readable m addr n)
    (next : Trace m (k (readEffect m addr n).reads) (l (readEffect m addr n).reads) es) :
    Trace m (perform v (.load addr n) fun e => k e.reads)
      (perform v (.load addr n) fun e => l e.reads) (readEvent m addr n :: es) := by
  intro p f g io
  obtain ⟨t,h,raw,obs,out,keep⟩ := next p f g io
  obtain ⟨got,same⟩ := LocalCLookupIO.load live
  change LocalCFrame.install m (.load addr n) (readEffect m addr n) = m at same
  unfold perform
  simp only [if_pos (LocalCLookupIO.publicLoad pub)]
  refine ⟨t,h,.access got ?_,.access got ?_,out,keep⟩
  · rw [same]
    exact raw
  · rw [same]
    exact obs

theorem Trace.send {c : Call} {rc : Option Nat} {saved : Option (List Nat)}
    {bs : List Nat} {ans : Answer} (ret : Returns c rc saved bs ans) :
    Trace m (discard false c rc saved) (discard true c rc saved) [.output 3 c ans] := by
  intro p f g io
  obtain ⟨_,_,obs,out,raw,same⟩ := forwarding (fun _ => true) p m (d := 3) (by decide) io ret
  exact ⟨out,_,appendEval (k := fun _ => .done ()) raw .done,
    appendEval (k := fun _ => .done ()) obs .done,same,rfl⟩

theorem Trace.putChar (c : Nat) : Trace m (char false c) (char true c) [charEvent c] :=
  Trace.send (.putc c)

theorem Trace.putText (s : String) (ok : ∀ b ∈ text s, 0 < b ∧ b < 256)
    (fits : (text s).length ≤ 4096) : Trace m (puts false s) (puts true s) [textEvent s] :=
  Trace.send (.puts 0 ok fits)

theorem Trace.number (first : Bool) (id : Nat) (size : id < 2^64) :
    Trace m (LocalCRecord.print false (pair first id))
      (LocalCRecord.print true (pair first id)) [idEvent first id] :=
  Trace.send (.formatted (pairFits first id size).1 (pairFits first id size).2)

run_cmd do
  checkNativeProofAxioms ``Trace.runs
  checkNativeProofAxioms ``Trace.done
  checkNativeProofAxioms ``Trace.thenDo
  checkNativeProofAxioms ``Trace.read
  checkNativeProofAxioms ``Trace.fetch
  checkNativeProofAxioms ``Trace.send
  checkNativeProofAxioms ``Trace.putChar
  checkNativeProofAxioms ``Trace.putText
  checkNativeProofAxioms ``Trace.number

end NativeProof.LocalCReleaseIds
