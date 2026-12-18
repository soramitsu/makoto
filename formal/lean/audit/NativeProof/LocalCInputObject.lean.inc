import LocalCInputData
import LocalCDecision

/-!
Only a nonempty input accesses the new Block. Its pointer and identity
come from memory. The loop and memcpy preserve both fields as well as
all bytes outside the two written ranges.
-/
namespace NativeProof.LocalCInput
open LocalCFrame (Memory Visible Byte window value inside)
open LocalCMove (Public Readable Writable)
open LocalCCandidate (metadata)
open LocalCHash (Same)
open LocalCTest (word)
open LocalCEvaluation (Inserts Policy)
open LocalCLookupIO (seq)
open LocalCImages (Code)

structure Fresh (v : Visible) (m : Memory) (block id dst ptr serial n : Nat) : Prop where
  pointer : word v m block 8 = some ptr
  identity : word v m (block+16) 8 = some serial
  original : Public v (block+24) n
  scratch : Writable m (block+24) n
  payload : Public v ptr n
  grant : Writable m ptr n
  nonnull : ptr ≠ 0
  bound : ptr+n < 2^64
  serialBound : serial < 2^64
  endBlock : block+40 < 2^64
  separate : ptr+n ≤ block ∨ block+40 ≤ ptr
  idBlock : id+8 ≤ block ∨ block+40 ≤ id
  idPtr : id+8 ≤ ptr ∨ ptr+n ≤ id
  dstPtr : dst+24 ≤ ptr ∨ ptr+n ≤ dst
  dstBlock : dst+24 ≤ block ∨ block+40 ≤ dst

structure Start (v : Visible) (m : Memory) (block id dst ptr serial : Nat) (bs : List Byte) : Prop where
  limit : bs.length ≤ 8
  ids : Public v id 8
  idSpace : Writable m id 8
  header : Public v dst 24
  dest : Writable m dst 24
  separation : id+8 ≤ dst ∨ dst+24 ≤ id
  empty : bs = [] → ptr = 0
  fresh : bs ≠ [] → Fresh v m block id dst ptr serial bs.length

structure Done (v : Visible) (m u : Memory) (block id dst ptr serial : Nat) (bs : List Byte) : Prop where
  live : Readable u dst 24
  fields : metadata u dst = ⟨ptr,bs.length,bs.length⟩
  data : LocalCDecision.data u dst = bs
  bytes : Readable u ptr bs.length
  original : Readable u (block+24) bs.length
  identity : word v u id 8 = some (if bs = [] then 0 else serial)
  frame : ∀ j, ¬inside ⟨block+24,bs.length⟩ j → ¬inside ⟨ptr,bs.length⟩ j →
    ¬inside ⟨id,8⟩ j → ¬inside ⟨dst,24⟩ j → u j = m j

structure Staged (v : Visible) (m t : Memory) (block id dst ptr serial : Nat) (bs : List Byte) : Prop where
  bytes : Readable t ptr bs.length
  image : (window t ⟨ptr,bs.length⟩).map value = bs
  original : Readable t (block+24) bs.length
  idSpace : Writable t id 8
  dest : Writable t dst 24
  pointer : bs ≠ [] → word v t block 8 = some ptr
  identity : bs ≠ [] → word v t (block+16) 8 = some serial
  frame : ∀ j, ¬inside ⟨block+24,bs.length⟩ j → ¬inside ⟨ptr,bs.length⟩ j → t j = m j

def stage (v : Visible) (block : Nat) (bs : List Byte) : Code :=
  if bs = [] then .done () else seq (fill v (block+24) bs) (copy v block bs.length)

def steps (bs : List Byte) := if bs = [] then 0 else bs.length+2

variable {v : Visible} {m t u : Memory} {block id dst ptr serial : Nat} {bs : List Byte}

theorem stageInserts (v : Visible) (block : Nat) (bs : List Byte) :
    Inserts v (stage v block bs) (stage v block bs) := by
  unfold stage
  split
  · exact .done
  · exact seqInserts (fillInserts ..) (copyInserts ..)

theorem prepared (p : Policy) (env : Start v m block id dst ptr serial bs) :
    ∃ t, Runs p (stage v block bs) m t (steps bs) ∧ Staged v m t block id dst ptr serial bs := by
  unfold stage steps
  split
  · rename_i empty
    subst bs
    exact ⟨m,Runs.done p m,⟨fun i hi => (Nat.not_lt_zero i hi).elim, rfl, fun i hi => (Nat.not_lt_zero i hi).elim,
      env.idSpace, env.dest, fun ne => (ne rfl).elim, fun ne => (ne rfl).elim, fun _ _ _ => rfl⟩⟩
  · rename_i nonempty
    have raw := env.fresh nonempty
    have limit := env.limit
    have distinct := raw.separate
    have idDistinct := raw.idBlock
    have dstDistinct := raw.dstBlock
    have endBlock := raw.endBlock
    obtain ⟨s,loop,write⟩ := filled (bs := bs) p raw.original raw.scratch
    have got := (write.same (b := block) (n := 8) (by omega)).wordAt v
    have valid : LocalCMove.Valid v s ptr (block+24) bs.length false :=
      ⟨raw.original, raw.payload, write.live,
        (write.same (by omega)).writable raw.grant, fun _ => by omega, by omega,
        raw.nonnull, by omega, raw.bound, by omega⟩
    obtain ⟨t,call,moved⟩ := copied p (got.trans raw.pointer) valid write.image
    refine ⟨t,loop.seq call,⟨moved.live,moved.bytes, (moved.same (by omega)).readable write.live,
      ?_, ?_, ?_, ?_, fun j orig buf => (moved.frame j buf).trans (write.frame j orig)⟩⟩
    · exact (moved.same raw.idPtr).writable ((write.same (by omega)).writable env.idSpace)
    · exact (moved.same raw.dstPtr).writable ((write.same (by omega)).writable env.dest)
    · intro _
      rw [(moved.same (b := block) (n := 8) (by omega)).wordAt v, got]
      exact raw.pointer
    · intro _
      rw [(moved.same (b := block+16) (n := 8) (by omega)).wordAt v,
        (write.same (b := block+16) (n := 8) (by omega)).wordAt v]
      exact raw.identity

run_cmd do
  checkNativeProofAxioms ``stageInserts
  checkNativeProofAxioms ``prepared

end NativeProof.LocalCInput
