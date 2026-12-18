import LocalCHashMemory

/-!
State invariant for the C hash loop. Prefixes already consumed impose
no demands on subsequent payload reads. A null payload is admitted
when the guard fails immediately.
-/
namespace NativeProof.LocalCHash
open LocalCFrame (Memory Visible Byte Effect inside)
open LocalCTest (word)
open LocalCMove (Public Writable)
open LocalCStored (Address)

structure Slots where
  index : Nat
  slot : Nat
  key : Nat

def Stable (s : Slots) (m u : Memory) :=
  ∀ j, ¬inside ⟨s.index,8⟩ j → ¬inside ⟨s.slot,8⟩ j → u j = m j

def Outside (s : Slots) (b n : Nat) :=
  Separate s.index b n ∧ Separate s.slot b n

structure Layout (s : Slots) (data len : Nat) : Prop where
  ii : Address s.index
  hh : Address s.slot
  distinct : Separate s.index s.slot 8
  pointer : Outside s s.key 8
  size : Outside s (s.key+8) 8
  start : len ≠ 0 → data ≠ 0
  endByte : data+len < 2^64
  separate : Outside s data len
  small : len ≤ 8

structure Locals (v : Visible) (m : Memory) (s : Slots) : Prop where
  publicIndex : Public v s.index 8
  publicSlot : Public v s.slot 8
  index : Writable m s.index 8
  slot : Writable m s.slot 8

structure Source (v : Visible) (m : Memory) (s : Slots) (data i : Nat) (bs : List Byte) : Prop where
  length : word v m (s.key+8) 8 = some (i + bs.length)
  dataPtr : bs ≠ [] → word v m s.key 8 = some data
  payload : ∀ j (h : j < bs.length), word v m (data+(i+j)) 1 = some bs[j].val

structure Input (v : Visible) (m : Memory) (s : Slots) (data : Nat) (bs : List Byte) : Prop where
  locals : Locals v m s
  layout : Layout s data bs.length
  source : Source v m s data 0 bs

structure State (v : Visible) (m : Memory) (s : Slots) (data i h : Nat) (bs : List Byte) : Prop where
  layout : Layout s data (i+bs.length)
  source : Source v m s data i bs
  index : word v m s.index 8 = some i
  slot : word v m s.slot 8 = some h
  bound : h < 4

variable {m u t : Memory} {v : Visible} {s : Slots} {data i h x : Nat} {bs : List Byte}

theorem Stable.trans (first : Stable s m u) (last : Stable s u t) : Stable s m t :=
  fun j hi hh => (last j hi hh).trans (first j hi hh)

theorem Stable.word {b n : Nat} (same : Stable s m u) (outside : Outside s b n)
    (read : LocalCTest.word v m b n = some x) : LocalCTest.word v u b n = some x := by
  have eq : LocalCFrame.window u ⟨b,n⟩ = LocalCFrame.window m ⟨b,n⟩ := by
    apply List.ext_getElem
    · simp [LocalCFrame.window]
    · intro j _ hi
      simp [LocalCFrame.window] at hi ⊢
      rcases outside with ⟨a,b⟩
      unfold Separate at a b
      apply same <;> simp only [inside] <;> omega
  simpa only [LocalCTest.word, LocalCTest.bytes, eq] using read

theorem Source.preserved (src : Source v m s data i bs) (layout : Layout s data (i+bs.length))
    (same : Stable s m u) : Source v u s data i bs := by
  refine ⟨same.word layout.size src.length, fun nz => same.word layout.pointer (src.dataPtr nz), ?_⟩
  intro j hj
  apply same.word _ (src.payload j hj)
  obtain ⟨a,b⟩ := layout.separate
  unfold Separate at a b
  unfold Outside Separate
  omega

theorem Source.next {b : Byte} (src : Source v m s data i (b::bs)) :
    Source v m s data (i+1) bs := by
  refine ⟨?_, fun _ => src.dataPtr (by simp), ?_⟩
  · rw [show i+1+bs.length = i+(b::bs).length by simp; omega]
    exact src.length
  · intro j hj
    rw [Nat.add_assoc i 1 j, Nat.add_comm 1 j]
    exact src.payload (j+1) (by simpa using hj)

theorem Source.head {b : Byte} (src : Source v m s data i (b::bs)) :
    word v m (data+i) 1 = some b.val :=
  src.payload 0 (by simp)

theorem startState (env : Input v m s data bs) :
    ∃ u e t g, Stored v m s.slot 0 (write s.slot 0) u e ∧
      Stored v u s.index 0 (write s.index 0) t g ∧
      Stable s m t ∧ State v t s data 0 0 bs := by
  have sep := env.layout.distinct
  have layout : Layout s data (0+bs.length) := by simpa using env.layout
  obtain ⟨u,e,slot⟩ := assign env.locals.publicSlot env.locals.slot (x := 0) (by decide)
  have still : Writable u s.index 8 := by
    intro j hj
    have outside : ¬inside ⟨s.slot,8⟩ (s.index+j) := by
      unfold Separate at sep
      simp only [inside]
      omega
    rw [slot.same _ outside]
    exact env.locals.index _ hj
  obtain ⟨t,g,index⟩ := assign env.locals.publicIndex still (x := 0) (by decide)
  have eq : Stable s m t := fun j hi hh => (index.same j hi).trans (slot.same j hh)
  exact ⟨u,e,t,g,slot,index,eq,layout,env.source.preserved layout eq,index.written,
    stableWord index.same sep slot.written, by decide⟩

def step (h : Nat) (b : Byte) := (3*h + b.val) % 4

theorem arithmetic {b : Byte} (bound : h < 4) :
    3*h + b.val ≤ 264 ∧ 3*h + b.val < 2^64 ∧ step h b < 4 := by
  refine ⟨by omega, by omega, Nat.mod_lt _ (by decide)⟩

theorem nextState {b : Byte} (st : State v m s data i h (b::bs)) :
    ∃ u e t g, Stored v m s.slot (step h b) (write s.slot (step h b)) u e ∧
      Stored v u s.index (i+1) (increment s.index) t g ∧
      g.result = .bytes (encode (i+1)) ∧ Stable s m t ∧
      State v t s data (i+1) (step h b) bs := by
  have bound := (arithmetic (b := b) st.bound).2.2
  have small := st.layout.small
  simp only [List.length_cons] at small
  have sep := st.layout.distinct
  obtain ⟨u,e,slot⟩ := assign (wordVisible st.slot) (wordWritable st.slot)
    (x := step h b) (by omega)
  have old := stableWord slot.same (b := s.index) (n := 8)
    (by unfold Separate at *; omega) st.index
  obtain ⟨t,g,index,result⟩ := advance old (by omega)
  have eq : Stable s m t := fun j hi hh => (index.same j hi).trans (slot.same j hh)
  have layout : Layout s data (i+1+bs.length) := by
    rw [show i+1+bs.length = i+(b::bs).length by simp; omega]
    exact st.layout
  exact ⟨u,e,t,g,slot,index,result,eq,layout,st.source.next.preserved layout eq,
    index.written, stableWord index.same sep slot.written, bound⟩

run_cmd do
  checkNativeProofAxioms ``Stable.trans
  checkNativeProofAxioms ``Stable.word
  checkNativeProofAxioms ``Source.preserved
  checkNativeProofAxioms ``Source.next
  checkNativeProofAxioms ``Source.head
  checkNativeProofAxioms ``startState
  checkNativeProofAxioms ``arithmetic
  checkNativeProofAxioms ``nextState

end NativeProof.LocalCHash
