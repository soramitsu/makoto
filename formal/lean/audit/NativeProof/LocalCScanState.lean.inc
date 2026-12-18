import LocalCDecision
import LocalCHashMemory
import LocalCCandidateCaller

/-!
Search reuses two locals, at and k. Every input below is a fact about
the initial memory. Writes to either local preserve the other sources.
Only the two locals are reserved. Descriptors and payloads can share
readable storage, including a common candidate and query payload.
-/
namespace NativeProof.LocalCSearch
open LocalCFrame (Memory Visible inside window)
open LocalCMove (Public Writable Readable)
open LocalCCandidate (entry Header Payload metadata)
open LocalCDecision (data Input)
open LocalCAggregate (saved Separate)
open LocalCTest (word)

structure Slots where
  before : Nat
  i : Nat
  k : Nat
  q : Nat
  owner : Nat

def Outside (s : Slots) (a n : Nat) := Separate s.k a n ∧ LocalCHash.Separate s.i a n

def Stable (s : Slots) (m u : Memory) :=
  ∀ j, ¬ inside ⟨s.k,24⟩ j → ¬ inside ⟨s.i,8⟩ j → u j = m j

structure Vector (v : Visible) (m : Memory) (s : Slots) (a : Nat) : Prop where
  head : Header m a
  pub : Public v a 24
  pay : Payload m a
  exposed : Public v (metadata m a).ptr (metadata m a).len
  fields : Outside s a 24
  payload : Outside s (metadata m a).ptr (metadata m a).len

structure Start (v : Visible) (m : Memory) (s : Slots) (base ptr n : Nat) : Prop where
  current : word v m s.owner 8 = some ptr
  length : word v m (ptr+8) 8 = some n
  before : word v m s.before 8 = some base
  limit : n ≤ 8
  ownerRange : Outside s s.owner 8
  lengthRange : Outside s (ptr+8) 8
  beforeRange : Outside s s.before 8
  query : Vector v m s s.q
  row : ∀ j, j < n → Vector v m s (entry base j)
  independent : Separate s.k s.i 8
  localIndex : Public v s.i 8
  localKey : Public v s.k 24
  indexSpace : Writable m s.i 8
  keySpace : Writable m s.k 24
  aligned : s.k % 8 = 0
  address : s.k ≠ 0 ∧ s.k+24 < 2^64
  indexAddress : s.i ≠ 0 ∧ s.i % 8 = 0 ∧ s.i+8 < 2^64

structure State (v : Visible) (m u : Memory) (s : Slots) (j : Nat) : Prop where
  same : Stable s m u
  slot : word v u s.i 8 = some j
  writable : Writable u s.k 24

variable {v : Visible} {m u t : Memory} {s : Slots} {j a len base ptr n : Nat}

theorem Stable.cell (same : Stable s m u) (outside : Outside s a len)
    {i : Nat} (bound : i < len) : u (a+i) = m (a+i) := by
  obtain ⟨k,id⟩ := outside
  unfold Separate at k
  unfold LocalCHash.Separate at id
  apply same <;> simp only [inside] <;> omega

theorem Stable.window (same : Stable s m u) (outside : Outside s a len) :
    LocalCFrame.window u ⟨a,len⟩ = LocalCFrame.window m ⟨a,len⟩ := by
  apply List.ext_getElem
  · simp [LocalCFrame.window]
  · intro i hi _
    simp [LocalCFrame.window] at hi ⊢
    exact same.cell outside hi

theorem Stable.word (same : Stable s m u) (outside : Outside s a len)
    {x : Nat} (read : word v m a len = some x) : word v u a len = some x := by
  simp only [LocalCTest.word,LocalCTest.bytes,same.window outside]
  exact read

theorem Stable.readable (same : Stable s m u) (outside : Outside s a len)
    (live : Readable m a len) : Readable u a len := by
  intro i hi
  rw [same.cell outside hi]
  exact live i hi

theorem Stable.fields (same : Stable s m u) (h : Outside s a 24) :
    metadata u a = metadata m a := by
  have field (off : Nat) (bound : off+8 ≤ 24) :
      LocalCImages.scalar u (a+off) 8 = LocalCImages.scalar m (a+off) 8 := by
    unfold LocalCImages.scalar
    rw [same.window]
    unfold Outside Separate LocalCHash.Separate at h ⊢
    omega
  unfold metadata
  rw [show LocalCImages.scalar u a 8 = LocalCImages.scalar m a 8 from field 0 (by decide), field 8 (by decide), field 16 (by decide)]

theorem Vector.preserved (vec : Vector v m s a) (same : Stable s m u) :
    Vector v u s a ∧ data u a = data m a := by
  have eq := same.fields vec.fields
  refine ⟨⟨⟨vec.head.nonnull, vec.head.aligned, vec.head.bound,
    same.readable vec.fields vec.head.live, by rw [eq]; exact vec.head.checked⟩, vec.pub,
    ⟨by rw [eq]; exact vec.pay.bound, by rw [eq]; exact same.readable vec.payload vec.pay.live⟩,
    by rw [eq]; exact vec.exposed, vec.fields, by rw [eq]; exact vec.payload⟩, ?_⟩
  rw [data, eq, same.window vec.payload, data]

theorem State.input (env : Start v m s base ptr n) (st : State v m u s j) (reached : j < n) :
    let a := entry base j
    Input v u s.i j a s.k s.q ∧ data u a = data m a ∧ data u s.q = data m s.q := by
  obtain ⟨left,l⟩ := (env.row j reached).preserved st.same
  obtain ⟨right,r⟩ := env.query.preserved st.same
  have qi := right.fields.2
  unfold LocalCHash.Separate at qi
  exact ⟨⟨st.slot, Nat.lt_of_lt_of_le reached env.limit, left.head, left.pay, right.head,
    left.pub, env.localKey, right.pub, st.writable, env.aligned, env.address, env.independent,
    right.fields.1, left.fields.1, by unfold Separate; omega, left.payload.1, left.exposed,
    fun _ => ⟨right.pay, right.exposed, right.payload.1⟩⟩, l, r⟩

theorem State.afterCopy (env : Start v m s base ptr n) (st : State v m u s j) (reached : j < n) :
    State v m (saved u (entry base j) s.k) s j := by
  have head := (st.input env reached).1.head
  refine ⟨fun x hk hi => (LocalCAggregate.outside hk).trans (st.same x hk hi),
    (LocalCAggregate.preservedWord env.independent _ _ _).trans st.slot, ?_⟩
  intro i hi
  obtain ⟨b, hb⟩ := LocalCAggregate.available (dst := s.k) head.live i hi
  simp [hb]

theorem afterIndex (env : Start v m s base ptr n) (same : Stable s m u)
    (writable : Writable u s.k 24) (edit : LocalCHash.unchanged s.i u t)
    (idx : word v t s.i 8 = some j) : State v m t s j := by
  refine ⟨fun x hk hi => (edit x hi).trans (same x hk hi), idx, ?_⟩
  intro i hi
  have sep := env.independent
  unfold Separate at sep
  rw [edit _ (by simp only [inside]; omega)]
  exact writable i hi

run_cmd do
  checkNativeProofAxioms ``Stable.cell
  checkNativeProofAxioms ``Stable.window
  checkNativeProofAxioms ``Stable.word
  checkNativeProofAxioms ``Stable.readable
  checkNativeProofAxioms ``Stable.fields
  checkNativeProofAxioms ``Vector.preserved
  checkNativeProofAxioms ``State.input
  checkNativeProofAxioms ``State.afterCopy
  checkNativeProofAxioms ``afterIndex

end NativeProof.LocalCSearch
