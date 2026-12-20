import LocalCSnapshotReply
import LocalCSnapshotSilent
import LocalCCleanupFinish

/-!
Reconstruct the original cleanup and locate its last six public calls.
The destructors and caller checks may add private measurements, but
the ordinary stream state is unchanged from entry to the error reply.
This fixes both projections without any input record or event list.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Eval matchesFiles)
open LocalCPrepare (count block)
open LocalCAppend (Denied)
open LocalCMove (Readable)
open LocalCTest (word)
open LocalCHash (joinEval)
open LocalCCleanup (cleanup destroyed returned outcome)

variable {v : Visible} {m s : Memory} {f g : Files} {key val : List Byte}

theorem cleanupProjection (p : Policy) (io : matchesFiles f g) (fail : Denied v s m key val)
    (row : word v m 6960 8 = some 1) (empty : word v m 6984 8 = some 0)
    (live : ∀ i, i < count key val → Readable m (block i) 36) :
    ∃ z r es, Eval p (cleanup v key val false) m f () z r es ∧
      bytes 2 (es ++ snapshotEvents z) = rowText ∧
      bytes 3 (es ++ snapshotEvents z) = statusText := by
  obtain ⟨u,drop,done⟩ := destroyed p fail row empty live
  obtain ⟨h,ds,same,raw,seen⟩ := drop.exec f g io
  obtain ⟨answer,request,attempt⟩ := done.inputs fail
  have bound := done.state.bound
  obtain ⟨add,z,k,rs,back,kept,left,right⟩ := returned p same done.state.s answer request
    attempt (done.table fail) done.state.row done.state.tick done.state.active (by omega)
  obtain ⟨r,_,reply,_⟩ := replyTrace (outcome fail done back).1 p f k kept
  have quiet (d : Nat) (pub : d < 4) :
      bytes d ((ds ++ (rs ++ replyEvents z)) ++ snapshotEvents z) =
      bytes d (replyEvents z ++ snapshotEvents z) := by
    rw [List.append_assoc,List.append_assoc,bytes_append,silent drop.inserted seen io same pub,
      List.nil_append,bytes_append,silent add right same kept pub,List.nil_append]
  exact ⟨z,r,_,joinEval raw (joinEval left reply),
    (quiet 2 (by decide)).trans (lineBytes z),(quiet 3 (by decide)).trans (statusBytes z)⟩

run_cmd checkNativeProofAxioms ``cleanupProjection

end NativeProof.LocalCSnapshot
