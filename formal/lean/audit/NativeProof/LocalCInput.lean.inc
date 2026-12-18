import LocalCInputObject
import LocalCInputHeader

/-!
Project the successful calls of number() to their returned n and list
of octets, so the bounds checks have already succeeded. Model the
local scalar temporaries (including b and the id pointer) by value.
The retained operations on the pointed-to objects are evaluated here.
For an empty vector there are only two stores. For a nonempty vector
the assignment to *id separates the load of b->id from the new load
of b->ptr used to construct the returned descriptor.
-/
namespace NativeProof.LocalCInput
open LocalCFrame (Visible Memory Byte window)
open LocalCEvaluation (Policy Eval Inserts)
open LocalCImages (Code)
open LocalCMove (Readable Writable Public)
open LocalCLookupIO (seq)
open LocalCCandidate (metadata)
open LocalCHash (Same encode encodeSize load loadInserts)
open LocalCTest (word)

def save (v : Visible) (block id dst : Nat) (bs : List Byte) : Code :=
  if bs = [] then seq (put v id (encode 0)) (put v dst (descriptor 0 0))
  else
    load v (block+16) 8 fun serial =>
    seq (put v id (encode serial)) (load v block 8 fun ptr =>
      put v dst (descriptor ptr bs.length))

def program (v : Visible) (block id dst : Nat) (bs : List Byte) :=
  seq (stage v block bs) (save v block id dst bs)

def tag (serial : Nat) (bs : List Byte) := if bs = [] then 0 else serial

theorem inserts (v : Visible) (block id dst : Nat) (bs : List Byte) :
    Inserts v (program v block id dst bs) (program v block id dst bs) := by
  apply seqInserts (stageInserts ..)
  unfold save
  split
  · exact seqInserts (putInserts ..) (putInserts ..)
  · exact loadInserts fun _ => seqInserts (putInserts ..) (loadInserts fun _ => putInserts ..)

variable {v : Visible} {m t q u : Memory} {block id dst ptr serial : Nat} {bs : List Byte}
  {p : Policy}

theorem saved (env : Start v m block id dst ptr serial bs)
    (ready : Staged v m t block id dst ptr serial bs)
    (identity : Runs p (put v id (encode (tag serial bs))) t q 1)
    (edit : Write t q id (encode (tag serial bs)))
    (result : Runs p (put v dst (descriptor ptr bs.length)) q u 1) :
    Runs p (save v block id dst bs) t u (if bs = [] then 2 else 4) := by
  unfold save
  split
  · rename_i empty
    subst bs
    rw [env.empty rfl] at result
    exact identity.seq result
  · rename_i nonempty
    have free := (env.fresh nonempty).idBlock
    have preserved : Same t q block 8 := edit.same (by rw [encodeSize]; omega)
    have current := (preserved.wordAt v).trans (ready.pointer nonempty)
    rw [tag,if_neg nonempty] at identity
    apply Runs.load (ready.identity nonempty)
    exact identity.seq (Runs.load (cont := fun x => put v dst (descriptor x bs.length)) current result)

theorem finish (env : Start v m block id dst ptr serial bs)
    (ready : Staged v m t block id dst ptr serial bs)
    (idWrite : Write t q id (encode (tag serial bs)))
    (hdr : Write q u dst (descriptor ptr bs.length)) : Done v m u block id dst ptr serial bs := by
  have lim := env.limit
  have addr : ptr < 2^64 := by
    by_cases empty : bs = []
    · rw [env.empty empty]; decide
    · have bound := (env.fresh empty).bound
      omega
  have num : tag serial bs < 2^64 := by
    unfold tag
    split
    · decide
    · exact (env.fresh (by assumption)).serialBound
  have sep := env.separation
  have keep : Same q u id 8 := hdr.same (by rw [width]; exact sep)
  have original : Same t u (block+24) bs.length := by
    by_cases h : bs = []
    · subst bs; exact fun i hi => (Nat.not_lt_zero i hi).elim
    · have idBlock := (env.fresh h).idBlock
      have dstBlock := (env.fresh h).dstBlock
      have left : Same t q (block+24) bs.length := idWrite.same (by rw [encodeSize]; omega)
      have right : Same q u (block+24) bs.length := hdr.same (by rw [width]; omega)
      exact fun i hi => (right i hi).trans (left i hi)
  have payload : Same t u ptr bs.length := by
    by_cases h : bs = []
    · subst bs; exact fun i hi => (Nat.not_lt_zero i hi).elim
    · have idPtr := (env.fresh h).idPtr
      have dstPtr := (env.fresh h).dstPtr
      have left : Same t q ptr bs.length := idWrite.same (by rw [encodeSize]; omega)
      have right : Same q u ptr bs.length := hdr.same (by rw [width]; omega)
      exact fun i hi => (right i hi).trans (left i hi)
  obtain ⟨live,fields⟩ := hdr.header addr (by omega)
  refine ⟨live, fields, ?_, payload.readable ready.bytes, original.readable ready.original,
    (keep.wordAt v).trans (idWrite.word env.ids num), ?_⟩
  · rw [LocalCDecision.data,fields]
    exact (congrArg (List.map LocalCFrame.value) payload.image).trans ready.image
  · intro j ho hb hi hd
    rw [hdr.frame _ (by rw [width]; exact hd), idWrite.frame _ (by rw [encodeSize]; exact hi)]
    exact ready.frame j ho hb

theorem checkedCount (p : Policy) (env : Start v m block id dst ptr serial bs) :
    ∃ u, Runs p (program v block id dst bs) m u (if bs = [] then 2 else bs.length+6) ∧
      Done v m u block id dst ptr serial bs := by
  obtain ⟨t,run,ready⟩ := prepared p env
  obtain ⟨q,identity,idWrite⟩ := store (bs := encode (tag serial bs)) (a := id) (m := t)
    (v := v) p (by rw [encodeSize]; exact env.ids) (by rw [encodeSize]; exact ready.idSpace)
  have sep := env.separation
  have same : Same t q dst 24 := idWrite.same (by rw [encodeSize]; omega)
  obtain ⟨u,result,hdr⟩ := store (bs := descriptor ptr bs.length) (a := dst) (m := q)
    (v := v) p (by rw [width]; exact env.header) (by rw [width]; exact same.writable ready.dest)
  have ran := run.seq (saved env ready identity idWrite result)
  have count : steps bs + (if bs = [] then 2 else 4) =
      if bs = [] then 2 else bs.length+6 := by
    unfold steps
    split <;> rfl
  rw [count] at ran
  exact ⟨u,ran,finish env ready idWrite hdr⟩

theorem check (p : Policy) (env : Start v m block id dst ptr serial bs) :
    let code := program v block id dst bs
    Inserts v code code ∧ ∃ u es, (∀ f, Eval p code m f () u f es) ∧
      Done v m u block id dst ptr serial bs := by
  obtain ⟨u,⟨es,ran,_⟩,out⟩ := checkedCount p env
  exact ⟨inserts ..,u,es,ran,out⟩

run_cmd do
  checkNativeProofAxioms ``inserts
  checkNativeProofAxioms ``saved
  checkNativeProofAxioms ``finish
  checkNativeProofAxioms ``checkedCount
  checkNativeProofAxioms ``check

end NativeProof.LocalCInput
