import LocalCCommitIDs

/-!
Successful growth writes the bucket ID and then capacity. Each
assignment evaluates c separately before loading the right-hand
operand. No owner address, bucket ID or capacity is embedded in
the program. The length is still zero when these stores finish.
-/
namespace NativeProof.LocalCCommit
open LocalCFrame (Visible Memory inside)
open LocalCEvaluation (Policy Inserts)
open LocalCPrepare (Static Run Same assign assigned assignInserts zeroWord)
open LocalCEntry (Stamp zeroPart)
open LocalCTableInit (Zero)
open LocalCHash (load loadInserts)
open LocalCTest (word)
open LocalCLookupIO (seq)

def fields (v : Visible) :=
  seq (load v 48 8 fun c => load v 7040 8 fun id => assign v c id)
    (load v 48 8 fun c => load v 232 8 fun cap => assign v (c+16) cap)

variable {m : Memory} {v : Visible} {a id : Nat}

theorem fieldsInserts (v : Visible) : Inserts v (fields v) (fields v) :=
  LocalCHash.joinInserts (loadInserts fun _ => loadInserts fun _ => assignInserts ..)
    (loadInserts fun _ => loadInserts fun _ => assignInserts ..)

theorem stamped (p : Policy) (s : Static v m)
    (ptr : word v m 48 8 = some a) (lo : 256 ≤ a) (hi : a+24 ≤ 864)
    (bucket : word v m 7040 8 = some id) (small : id < 2^64)
    (cap : word v m 232 8 = some 1) (owners : Zero m 256 608) :
    ∃ t, Run v p (fields v) m t ∧ Stamp v m t a id := by
  have length : word v m (a+8) 8 = some 0 :=
    zeroWord (s.pub (by omega)) (zeroPart owners (by omega) (by omega))
  obtain ⟨u,save,first⟩ := assigned (a := a) p s (by omega) small
  obtain ⟨t,write,last⟩ := assigned (a := a+16) (x := 1) p (s.after first.map) (by omega) (by decide)
  have owner := (first.keep (b := 48) (n := 8) (by omega)).wordAt ptr
  have size := (first.keep (b := 232) (n := 8) (by omega)).wordAt cap
  refine ⟨t,?_,⟨(last.keep (by omega)).wordAt first.got,
    (last.keep (by omega)).wordAt ((first.keep (by omega)).wordAt length),last.got⟩,
    first.map.trans last.map,?_⟩
  · unfold fields
    apply Run.thenDo (u := u)
    · apply Run.read ptr (fun _ => loadInserts fun _ => assignInserts ..)
      exact Run.read bucket (fun _ => assignInserts ..) save
    · apply Run.read owner (fun _ => loadInserts fun _ => assignInserts ..)
      exact Run.read size (fun _ => assignInserts ..) write
  · intro j outside
    simp only [inside] at outside
    exact (last.frame j (by simp only [inside]; omega)).trans
      (first.frame j (by simp only [inside]; omega))

run_cmd do
  checkNativeProofAxioms ``fieldsInserts
  checkNativeProofAxioms ``stamped

end NativeProof.LocalCCommit
