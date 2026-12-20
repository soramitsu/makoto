import LocalCRegrantState
import LocalCPreparePair

/-!
A placement describes the allocator answer for this argument. A null
descriptor needs no grant. Any two simultaneous byte ranges must be
disjoint, with no restriction on overlap with a previous lifetime.
Serial numbers count prior grants, including those already released.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Memory Visible Byte Cell window inside)
open LocalCPrepare (block event Same used)
open LocalCRegrant (Registered Captured Counts Far)
open LocalCMove (Readable)
open LocalCCandidate (metadata)
open LocalCDecision (data)
open LocalCTest (word)

structure Place (a : Nat) (xs : List Byte) : Prop where
  null : xs = [] → a = 0
  range : xs ≠ [] → 8192 ≤ a ∧ a+xs.length ≤ 8208

structure Plan (a b : Nat) (key val : List Byte) : Prop where
  keyAt : Place a key
  valAt : Place b val
  apart : a+key.length ≤ b ∨ b+val.length ≤ a

def Room (m : Memory) (a : Nat) (xs : List Byte) := ∀ j, j < xs.length → m (a+j) = .freed

def idOf (s : Nat) (xs : List Byte) := if xs = [] then 0 else s+1

structure Active (v : Visible) (m : Memory) (i s a : Nat) (xs : List Byte) : Prop where
  registered : Registered v m i s a xs.length
  captured : Captured m i s a xs.length
  original : window m ⟨block i+24,xs.length⟩ = xs.map Cell.byte
  rest : ∀ j, xs.length ≤ j → j < 12 → m (block i+24+j) = .byte 0

structure Object (v : Visible) (m : Memory) (i s a id dst : Nat) (xs : List Byte) : Prop where
  place : Place a xs
  limit : xs.length ≤ 8
  header : Readable m dst 24
  fields : metadata m dst = ⟨a,xs.length,xs.length⟩
  bytes : Readable m a xs.length
  value : data m dst = xs
  identity : word v m id 8 = some (idOf s xs)
  active : xs ≠ [] → Active v m i s a xs

def Spared (i a id dst : Nat) (xs : List Byte) (j : Nat) :=
  (xs ≠ [] → Far i a xs.length j) ∧ ¬inside ⟨id,8⟩ j ∧ ¬inside ⟨dst,24⟩ j

structure Returned (v : Visible) (m u : Memory) (i s a id dst : Nat) (xs : List Byte) : Prop where
  counts : Counts v u (used i xs) (used s xs)
  obj : Object v u i s a id dst xs
  frame : ∀ j, Spared i a id dst xs j → u j = m j

variable {m u : Memory} {v : Visible} {i s a id dst : Nat} {xs : List Byte}

theorem Active.keep (old : Active v m i s a xs) (limit : xs.length ≤ 8)
    (blk : Same m u (block i) 36) (log : Same m u (event i) 32) :
    Active v u i s a xs := by
  have field (off n : Nat) (bound : off+n ≤ 36) : Same m u (block i+off) n := by
    intro j hj
    rw [Nat.add_assoc]
    exact blk _ (by omega)
  have body : LocalCHash.Same m u (event i+8) 24 := by
    intro j hj
    rw [Nat.add_assoc]
    exact log _ (by omega)
  have reg := old.registered
  refine ⟨⟨(field 0 8 (by decide)).wordAt reg.pointer,(field 8 8 (by decide)).wordAt reg.size,
    (field 16 8 (by decide)).wordAt reg.identity⟩,
    ⟨(log 0 (by decide)).trans old.captured.tag,body.image.trans old.captured.data⟩,
    (LocalCHash.Same.image (field 24 xs.length (by omega))).trans old.original,?_⟩
  exact fun j lo hi => (field 24 12 (by decide) j hi).trans (old.rest j lo hi)

theorem Object.keep (obj : Object v m i s a id dst xs)
    (desc : Same m u dst 24) (ids : Same m u id 8) (payload : Same m u a xs.length)
    (slots : xs ≠ [] → Same m u (block i) 36 ∧ Same m u (event i) 32) :
    Object v u i s a id dst xs := by
  have head : LocalCHash.Same m u dst 24 := desc
  have same : metadata u dst = metadata m dst := by
    unfold metadata
    rw [show LocalCImages.scalar u dst 8 = LocalCImages.scalar m dst 8 from head.field 0 (by decide),
      head.field 8 (by decide),head.field 16 (by decide)]
  refine ⟨obj.place,obj.limit,desc.live obj.header,same.trans obj.fields,payload.live obj.bytes,?_,
    ids.wordAt obj.identity,fun ne => (obj.active ne).keep obj.limit (slots ne).1 (slots ne).2⟩
  refine Eq.trans ?_ obj.value
  rw [data,data,same,obj.fields,LocalCHash.Same.image payload]

run_cmd do
  checkNativeProofAxioms ``Active.keep
  checkNativeProofAxioms ``Object.keep

end NativeProof.LocalCReuse
