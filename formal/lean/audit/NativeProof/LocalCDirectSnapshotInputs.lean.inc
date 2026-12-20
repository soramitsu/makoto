import LocalCDirectCleanup
import LocalCSnapshotInputs

/-!
The ordinary public files at the drop boundary are exactly the files
returned by record_inputs. Use determinism at each join to transfer
the two known submissions to the prefix of the actual refusal run.
The input theorem applies to any first insertion failure setting.
-/
namespace NativeProof.LocalCSnapshot
open LocalCFrame (Visible Memory Byte)
open LocalCEvaluation (Policy Files Event Eval matchesFiles)
open LocalCEnter (Order plain)
open LocalCPrepare (Initial Valid booted paired clockAt)
open LocalCAppend (Spare startup arguments sameResult setupRun denied handoff)
open LocalCCleanup (prefixCode)
open LocalCGuardLog (Difference)
open LocalCHash (joinEval)
open LocalCLookup (unique)
open LocalStdioEffects (logical)
open LocalCRecord (text)

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected LocalCDecision.data

variable {v : Visible} {m t : Memory} {f g h : Files} {es : List Event}
  {order : List (Fin 4)} {delta : Difference} {key val : List Byte} {rows r : Nat}

theorem inputOutput (p : Policy) (o : Order) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (grant : Spare v m) (perm : order.Perm [0,1,2,3])
    (good : Valid ⟨rows,1,r,key,val⟩)
    (raw : Eval p (plain v (LocalCPrepare.start v order ⟨rows,1,r,key,val⟩) o) m f () t h es) :
    logical (h 2) = logical (f 2) ∧ logical (h 3) = logical (f 3) ++ text (inputLine key val) := by
  obtain ⟨s,boot,zero⟩ := booted p init perm good.start good.limit good.flag good.attempt
  obtain ⟨s',also,attempt,kept⟩ := startup p init grant perm good.start good.limit good.attempt
  have eq : s = s' := sameResult boot also
  subst s'
  obtain ⟨u,read,inputs⟩ := paired p zero.rowState good.keyLimit good.valLimit good.skip
  obtain ⟨u',second,args⟩ := arguments p zero kept attempt good.keyLimit good.valLimit
  have eq : u = u' := sameResult read second
  subst u'
  obtain ⟨_,start⟩ := (boot.thenDo read).exec
  obtain ⟨before,w,record,seen,same,untouched⟩ := inputsTrace o.record inputs.inputs args p f g io
  obtain ⟨entry,tail,_,info⟩ := inputs.empty zero
  have room : LocalCLookup.Room u LocalCEntry.x 1 := by
    intro _ _ _
    rw [info]
    decide
  have now : LocalCGuardLog.Lookup (clockAt u) true := inputs.clockRead.symm ▸ inputs.allowed
  obtain ⟨_,_,_,_,_,_,_,_,_,_,lookup,_⟩ := LocalCLookup.checked p o.lookup same now
    (fun _ => untouched.trans fresh) different entry tail room
  rw [LocalCLookup.projection] at lookup
  have files : before = h := (unique (joinEval (start f) (joinEval record lookup)) raw).2.2.1
  subst h
  have add := LocalCRecord.inserted v o.record
  have stdout := (writtenBoth add seen io same (d := 2) (by decide)).1
  have stderr := (writtenBoth add seen io same (d := 3) (by decide)).1
  obtain ⟨out,err⟩ := inputsBytes u o.record key val
  rw [out,List.append_nil] at stdout
  rw [err] at stderr
  exact ⟨stdout,stderr⟩

theorem prefixOutput (p : Policy) (o : Order) (rev : Bool) (io : matchesFiles f g)
    (fresh : g 5 = LocalStdioEffects.initial 5) (different : ∀ a b, a ≠ b → delta a b ≠ 0)
    (init : Initial v m) (grant : Spare v m) (perm : order.Perm [0,1,2,3])
    (good : Valid ⟨rows,1,1,key,val⟩)
    (raw : Eval p (prefixCode v order o rev ⟨rows,1,1,key,val⟩) m f () t h es) :
    logical (h 2) = logical (f 2) ∧ logical (h 3) = logical (f 3) ++ text (inputLine key val) := by
  obtain ⟨_,_,_,_,_,before,_,_,⟨answer,args,_⟩,_,first,_⟩ :=
    handoff p o io fresh different init grant perm good
  obtain ⟨s,begin,call⟩ := setupRun p args answer
  obtain ⟨_,body,_⟩ := denied p rev call
  obtain ⟨_,last⟩ := (begin.thenDo body).exec
  have files : before = h := (unique (joinEval first (last before)) raw).2.2.1
  subst h
  exact inputOutput p o io fresh different init grant perm good first

run_cmd do
  checkNativeProofAxioms ``inputOutput
  checkNativeProofAxioms ``prefixOutput

end NativeProof.LocalCSnapshot
