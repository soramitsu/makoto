import LocalCReplyPrint
import LocalCReleaseIdsTrace

/-!
The printf and putchar events in snapshot. The first capacity has an
empty separator. Retain it as an argument of the formatted call.
Every output is on stdout (channel 2) and discards the library return.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Memory Visible)
open LocalCEvaluation (Tree Inserts Event chain)
open LocalCRecord (Code text)
open LocalCReply (stdout)
open LocalCPrint (output forwarding)
open LocalStdioForward (Piece render)
open LocalCLookupIO (appendEval)
open LocalCReleaseIds (Trace)
open LocalCRecordTail (pair pairFits)

def put (audit : Bool) (ch : Int) : Code :=
  let rc := some (ch % 256).toNat
  chain (fun _ => .done ())
    (if audit then Tree.forward 2 (.putc ch) rc none true Tree.done
     else Tree.send 2 (.putc ch) rc Tree.done)

def buckets : List Piece := [.text (text ",\"buckets\":[")]
def capacities : List Piece := [.text (text "],\"capacity\":[")]
def closeRow : List Piece := [.text (text "]}\n")]
def capacity (i n : Nat) := pair (i == 0) n

def putEvent (ch : Int) := Event.output 2 (.putc ch) (.value (ch % 256).toNat)
def printEvent (ps : List Piece) :=
  Event.output 2 (.formatted ps) (.value (output ps).length)

variable {v : Visible} {m : Memory}

theorem putInserts (ch : Int) : Inserts v (put false ch) (put true ch) :=
  .forward (by decide) (fun _ => .done)

theorem putTrace (ch : Int) : Trace m (put false ch) (put true ch) [putEvent ch] := by
  intro p f g io
  obtain ⟨_,_,obs,out,raw,same⟩ := forwarding (fun _ => true) p m (d := 2)
    (by decide) io (.putc ch)
  exact ⟨out,_,appendEval (k := fun _ => .done ()) raw .done,
    appendEval (k := fun _ => .done ()) obs .done,same,rfl⟩

theorem printTrace (ps : List Piece)
    (fits : render ps = some (output ps) ∧ (output ps).length < 4096) :
    Trace m (stdout false ps) (stdout true ps) [printEvent ps] := by
  intro p f g io
  obtain ⟨_,_,obs,out,raw,same⟩ := forwarding (fun _ => true) p m (d := 2)
    (by decide) io (.formatted fits.1 fits.2)
  exact ⟨out,_,appendEval (k := fun _ => .done ()) raw .done,
    appendEval (k := fun _ => .done ()) obs .done,same,rfl⟩

theorem capacityTrace (i : Nat) :
    Trace m (stdout false (capacity i 0)) (stdout true (capacity i 0))
      [printEvent (capacity i 0)] :=
  printTrace _ (pairFits (i == 0) 0 (by decide))

run_cmd do
  checkNativeProofAxioms ``putInserts
  checkNativeProofAxioms ``putTrace
  checkNativeProofAxioms ``printTrace
  checkNativeProofAxioms ``capacityTrace

end NativeProof.LocalCSnapshot
