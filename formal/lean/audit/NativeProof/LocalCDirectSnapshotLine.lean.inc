import LocalCDirectSnapshotInputs
import LocalCSnapshotCleanup

/-!
Join the initial input header with the two stream projections after
denial. Determinism identifies the reconstructed execution with any
completed first refusal evaluation, including its retained events.
The separate snapshot trace appends the final forty-seven bytes.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Event Eval matchesFiles)
open LocalStdioEffects (logical)
open LocalCEnter (Order)
open LocalCPrepare (Initial Valid)
open LocalCAppend (Spare)
open LocalCGuardLog (Difference)
open LocalCCleanup (original ready)
open LocalCRecord (text)

variable {v : Visible} {m z : Memory} {f g r : Files} {order : List (Fin 4)}
  {key val : List Byte} {rows : Nat} {delta : Difference} {es : List Event}

theorem firstOutput (p : Policy) (o : Order) (rev : Bool) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (grant : Spare v m) (perm : order.Perm [0,1,2,3])
    (good : Valid ⟨rows,1,1,key,val⟩)
    (exec : Eval p (original v order o rev ⟨rows,1,1,key,val⟩) m f () z r es) :
    bytes 2 (es ++ snapshotEvents z) = rowText ∧
    bytes 3 (es ++ snapshotEvents z) = text (inputLine key val) ++ statusText := by
  obtain ⟨_,_,_,add,_,t,h,w,ns,⟨counters,_,_,live,_,_,denied,_⟩,same,raw,ran⟩ :=
    ready p o rev io fresh different init grant perm good
  obtain ⟨out,err⟩ := prefixOutput p o rev io fresh different init grant perm good raw
  have first : bytes 2 ns = [] := by
    have projected := (writtenBoth add ran io same (d := 2) (by decide)).1
    exact List.append_cancel_left (projected.symm.trans
      (out.trans (List.append_nil (logical (f 2))).symm))
  have header : bytes 3 ns = text (inputLine key val) :=
    List.append_cancel_left (((writtenBoth add ran io same (d := 3) (by decide)).1).symm.trans err)
  obtain ⟨u,k,tail,run,body,status⟩ :=
    cleanupProjection p same denied counters.row counters.drops live
  obtain ⟨_,rfl,_,rfl⟩ := LocalCLookup.unique (LocalCHash.joinEval raw run) exec
  constructor
  · rw [List.append_assoc,bytes_append,first,List.nil_append,body]
  · rw [List.append_assoc,bytes_append,header,status]

run_cmd checkNativeProofAxioms ``firstOutput

end NativeProof.LocalCSnapshot
