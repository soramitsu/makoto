import LocalCPreparePair
import LocalCPrepareInitial
import LocalCEntryZero
import LocalCRecord

/-!
Recover lookup's input and the journal counter from the actual post-state
of the two reads. The lookup file is open and the transfer file is closed
by the surrounding stream protocol. No lookup argument or allocation count
is supplied by a trace.
-/
namespace NativeProof.LocalCPrepare
open LocalCFrame (Memory Visible Byte)
open LocalCEvaluation (Policy)
open LocalCEntry (x)
open LocalCLookup (Entry Tail)
open LocalCBucketEnd (initializedWord)
open LocalCImages (scalar)
open LocalCTransferLog (Clock)
open LocalCHash (bucket)
open LocalCLookupIO (seq)

attribute [local irreducible] scalar LocalCHash.selected LocalCDecision.data

variable {v : Visible} {m u : Memory} {flag : Nat} {key val : List Byte}

theorem First.rowState (h : First v m flag) : Row v m flag :=
  ⟨⟨⟨h.s,h.current,h.serial,h.tick⟩,by decide,fun j hj => by omega,h.free⟩,
    h.outside,h.row,h.drops,h.flag⟩

theorem Pair.input (h : Pair v m u flag key val) :
    LocalCEntry.Input v u (address 0 key) flag key := by
  have hi := h.left.limit
  have bound : address 0 key + key.length ≤ 8208 := by
    unfold address heap
    split <;> omega
  exact ⟨h.pool.s.pub (by decide),h.pool.s.space (by decide),h.inputs.flag,h.left.live,
    h.left.fields,hi,by omega,fun nil => if_pos nil,fun ne => by
      rw [address,if_neg ne]
      decide,h.pool.s.pub bound,h.left.bytes,h.left.value⟩

theorem Pair.admission (h : Pair v m u flag key val) (table : LocalCEntry.All v m)
    (old : LocalCEntry.External m) (permit : LocalCEntry.Available m flag key) :
    Entry v u x ∧ Tail v u x flag ∧ x.slot u = (bucket key).val ∧ LocalCEntry.Fits u flag :=
  LocalCEntry.established h.input (LocalCEntry.preserved table old h.frame).1
    (LocalCEntry.available table old h.frame permit)

theorem Pair.empty (h : Pair v m u flag key val) (init : First v m flag) :
    Entry v u x ∧ Tail v u x flag ∧ x.slot u = (bucket key).val ∧ x.info u = ⟨0,0,0⟩ := by
  apply LocalCEntry.initial h.input
  · intro j hj
    exact (h.frame _ (Or.inl (by omega))).trans (init.zeroTable j hj)
  · intro j hj
    exact (h.frame _ (Or.inr (Or.inl (by omega)))).trans (init.zeroOwners j hj)

def clock (key val : List Byte) : Clock := ⟨1,count key val,false,false⟩

def clockAt (m : Memory) : Clock := ⟨scalar m 6960 8,scalar m 888 8,scalar m 880 4 != 0,false⟩

theorem Pair.clockRead (h : Pair v m u flag key val) : clockAt u = clock key val := by
  unfold clockAt
  rw [(initializedWord h.row).2,(initializedWord h.pool.tick).2,(initializedWord h.outside).2]
  rfl

theorem Pair.allowed (h : Pair v m u flag key val) :
    LocalCGuardLog.Lookup (clock key val) true := by
  refine ⟨⟨rfl,by simp [clock],by simp [clock],?_⟩,by simp [clock],rfl,rfl⟩
  change count key val < 2^64
  have := h.pool.bounded
  omega

structure Command where
  rows : Nat
  insert : Nat
  refused : Nat
  key : List Byte
  val : List Byte

structure Valid (c : Command) : Prop where
  start : 1 ≤ c.rows
  limit : c.rows ≤ 35
  flag : c.insert ≤ 1
  attempt : c.refused ≤ 2
  keyLimit : c.key.length ≤ 8
  valLimit : c.val.length ≤ 8
  skip : c.insert = 0 → c.val = []

def start (v : Visible) (order : List (Fin 4)) (c : Command) :=
  seq (boot v order c.rows c.insert c.refused) (pair v c.key c.val)

theorem constructed (p : Policy) (init : Initial v m) {order : List (Fin 4)}
    (perm : order.Perm [0,1,2,3]) {c : Command} (good : Valid c) :
    ∃ t u, Run v p (start v order c) m u ∧ First v t c.insert ∧ Pair v t u c.insert c.key c.val := by
  obtain ⟨t,a,b⟩ := booted p init perm good.start good.limit good.flag good.attempt
  obtain ⟨u,d,e⟩ := paired p b.rowState good.keyLimit good.valLimit good.skip
  exact ⟨t,u,a.thenDo d,b,e⟩

run_cmd do
  checkNativeProofAxioms ``First.rowState
  checkNativeProofAxioms ``Pair.input
  checkNativeProofAxioms ``Pair.admission
  checkNativeProofAxioms ``Pair.empty
  checkNativeProofAxioms ``Pair.clockRead
  checkNativeProofAxioms ``Pair.allowed
  checkNativeProofAxioms ``constructed

end NativeProof.LocalCPrepare
