import LocalCAggregate
import LocalCCandidateFields

/-!
The caller evaluates all three by-value arguments to record_inputs
before entering the body, including the value descriptor on a removal.
Keep both 24-byte conversions intact. Decode each parameter from its
argument bytes rather than rereading its origin in the table harness.
-/
namespace NativeProof.LocalCRecord
open LocalCFrame (Visible Memory Byte window value)
open LocalCMove (Readable Public)
open LocalCCandidate (Fields metadata)
open LocalCTest (Read Twin Permutation word little fetch three loadWord scalar_kept
  val_three val_fetch val_loadWord)

def Descriptor (v : Visible) (m : Memory) (count addr : Nat) :=
  metadata m addr = ⟨0,0,0⟩ ∨
  ∃ i n, i < count ∧ 1 ≤ n ∧ n ≤ 8 ∧ metadata m addr = ⟨8192+8*i,n,n⟩ ∧
    word v m (896+40*i+8) 8 = some n ∧ word v m (896+40*i+16) 8 = some (i+1)

structure Input (v : Visible) (m : Memory) (count insert : Nat) : Prop where
  drops : word v m 6984 8 = some 0
  live : word v m 864 8 = some count
  bound : count ≤ 2
  flag : word v m 216 8 = some insert
  keyPub : Public v 24 24
  key : Readable m 24 24
  valPub : Public v 7008 24
  val : Readable m 7008 24
  left : Descriptor v m count 24
  right : Descriptor v m count 7008
  blocks : ∀ i, i < count → word v m (896+40*i) 8 = some (8192+8*i)

structure Params where
  key : Fields
  insert : Nat
  val : Fields

def field (xs : List Byte) (off : Nat) := little ((xs.drop off).take 8)
def decode (xs : List Byte) : Fields := ⟨field xs 0,field xs 8,field xs 16⟩

def args (o : Permutation) : Read Params :=
  three o (fetch .program 24 24) (loadWord .program 216 8) (fetch .program 7008 24)
    fun left flag right => .done ⟨decode left,flag,decode right⟩

variable {v : Visible} {m : Memory} {count insert : Nat}

theorem fields (m : Memory) (addr : Nat) :
    decode ((window m ⟨addr,24⟩).map value) = metadata m addr := by
  have one (off : Nat) (bound : off+8 ≤ 24) :
      field ((window m ⟨addr,24⟩).map value) off = LocalCImages.scalar m (addr+off) 8 := by
    unfold field LocalCImages.scalar
    congr 1
    apply List.ext_getElem
    · simp [window]; omega
    · intro i hi _
      simp [window,Nat.add_assoc]
  unfold decode
  rw [one 0 (by decide),one 8 (by decide),one 16 (by decide)]
  rfl

theorem argValue (o : Permutation) (env : Input v m count insert) :
    (args o).val v m = some ⟨metadata m 24,insert,metadata m 7008⟩ := by
  simp only [args,val_three,val_fetch,val_loadWord,env.flag,
    LocalCAggregate.publicBytes env.keyPub env.key,LocalCAggregate.publicBytes env.valPub env.val,
    Option.bind_some,Read.val,fields]

theorem argTwin (o : Permutation) : Twin v (args o) (args o) := by
  apply Twin.three o (Twin.fetch 24 24) (scalar_kept (.load 216 8)) (Twin.fetch 7008 24)
  rintro _ _ _ _ _ _ rfl rfl rfl
  exact Twin.ret rfl

run_cmd do
  checkNativeProofAxioms ``fields
  checkNativeProofAxioms ``argValue
  checkNativeProofAxioms ``argTwin

end NativeProof.LocalCRecord
