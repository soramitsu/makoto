import GrowC

/-!
Replay the events of the projected growth routine on a heap of disjoint
blocks. A name denotes a whole allocation. We make no claim about the
machine address or provenance of a name. Copying from an unallocated
block, reusing a live name and freeing twice are execution errors.
-/
namespace NativeProof.GrowHeap
open GrowC
open ByteReserve (Block Word)
abbrev Heap := Nat → Option (List UInt8)

def put (h : Heap) (i : Nat) (v : Option (List UInt8)) : Heap :=
  fun j => if j = i then v else h j

def applyEvent (h : Heap) : Event → Option Heap
  | .alloc _ none => some h
  | .alloc n (some i) =>
    if h i = none then some (put h i (some (List.replicate n 0))) else none
  | .copy i j n => do
    let src ← h i
    let dst ← h j
    if i ≠ j ∧ n ≤ src.length ∧ n ≤ dst.length then
      some (put h j (some (src.take n ++ dst.drop n)))
    else none
  | .release i =>
    if (h i).isSome then some (put h i none) else none

def replay (h : Heap) : List Event → Option Heap
  | [] => some h
  | e :: es => (applyEvent h e).bind (fun next => replay next es)

-- Zero capacity may carry a sentinel. It confers no ownership.
def owns (h : Heap) (b : Block) :=
  b.bytes.length ≠ 0 → ∃ i, b.ptr = some i ∧ h i = some b.bytes

def live (b : Block) : Option Nat :=
  if b.bytes.length = 0 then none else b.ptr

def retire (h : Heap) (b : Block) : Heap :=
  match live b with
  | none => h
  | some i => put h i none

private theorem move (h : Heap) (i q size : Nat) (xs : List UInt8)
    (src : h i = some xs) (fresh : h q = none) (larger : xs.length < size) :
    replay h [.alloc size (some q), .copy i q xs.length, .release i] =
      some (put (put h i none) q (some (xs ++ List.replicate (size - xs.length) 0))) := by
  have ne : i ≠ q := by
    intro same
    rw [same, fresh] at src
    contradiction
  simp [replay, applyEvent, fresh, put, ne, src, Nat.le_of_lt larger]
  funext j
  by_cases eq : j = i
  · subst j
    simp [put, ne]
  · by_cases dst : j = q
    · subst j
      simp [put, eq]
    · simp [put, eq, dst]

theorem transfer_bytes (h : Heap) (b : Block) (size q : Nat)
    (valid : b.valid) (owned : owns h b) (fresh : h q = none) (larger : b.bytes.length < size) :
    replay h (.alloc size (some q) :: transfer (live b) q b.bytes.length) =
      some (put (retire h b) q (some (b.reallocated size q).bytes)) := by
  rw [ByteReserve.copyBytes valid larger]
  by_cases empty : b.bytes.length = 0
  · have nil := List.length_eq_zero_iff.mp empty
    simp [replay, applyEvent, fresh, retire, live, nil, transfer]
  · obtain ⟨i, old, src⟩ := owned empty
    simp only [retire, live, if_neg empty, old, transfer]
    exact move h i q size b.bytes src fresh larger

theorem released (h : Heap) (b : Block) (q i : Nat) (bytes : List UInt8)
    (owned : owns h b) (fresh : h q = none) (old : live b = some i) :
    put (retire h b) q (some bytes) i = none := by
  have valid : b.bytes.length ≠ 0 := by
    intro empty
    simp [live, empty] at old
  obtain ⟨j, eq, src⟩ := owned valid
  rw [live, if_neg valid, eq, Option.some.injEq] at old
  subst j
  have ne : i ≠ q := by
    intro same
    rw [same, fresh] at src
    contradiction
  simp [put, retire, live, valid, eq, ne]

theorem frame (h : Heap) (b : Block) (q j : Nat) (bytes : List UInt8)
    (unrelated : live b ≠ some j) (other : j ≠ q) :
    put (retire h b) q (some bytes) j = h j := by
  cases old : live b with
  | none => simp [retire, old, put, other]
  | some i =>
    have ne : j ≠ i := by
      intro eq
      exact unrelated (by rw [eq, old])
    simp [retire, old, put, other, ne]

-- This assertion couples the actual receipt and its final pointer
-- to a concrete map of allocation identities, including untouched blocks.
def Represents (h : Heap) (b : Block) (stride : Nat) (r : Receipt) : Prop :=
  ∃ after c, replay h r.events = some after ∧ owns after c ∧ c.valid ∧
    c.ptr = r.ptr ∧ c.bytes.length = r.cap * stride ∧ c.len = b.len ∧
    c.bytes.take c.len = b.bytes.take b.len ∧
    (r.ok = false → after = h ∧ c = b) ∧
    (∀ i, live b = some i → r.ptr ≠ some i → after i = none) ∧
    (∀ i, live b ≠ some i → r.ptr ≠ some i → after i = h i)

private theorem kept (h : Heap) (b : Block) (stride cap : Nat) (ok : Bool)
    (events : List Event) (same : replay h events = some h) (valid : b.valid)
    (owned : owns h b) (size : b.bytes.length = cap * stride) :
    Represents h b stride ⟨ok, cap, b.ptr, events⟩ := by
  refine ⟨h, b, same, owned, valid, rfl, size, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
    ?_, fun _ _ _ => rfl⟩
  intro i old ne
  unfold live at old
  split at old
  · contradiction
  · exact (ne old).elim

theorem sound (len cap n stride : Word) (b : Block) (h : Heap) (answer : Option Nat)
    (room : len ≤ cap) (positive : stride ≠ 0) (valid : b.valid)
    (size : b.bytes.length = cap.toNat * stride.toNat)
    (owned : owns h b) (fresh : ∀ q, answer = some q → h q = none) :
    Represents h b stride.toNat (run program len cap n stride b.ptr answer) := by
  rw [receipt _ _ _ _ _ _ room positive]
  cases plan : WideReserve.nativePlan len cap n stride with
  | fits | refuse =>
    exact kept h b _ _ _ _ rfl valid owned size
  | request next =>
    cases answer with
    | none => exact kept h b _ _ _ _ rfl valid owned size
    | some q =>
      obtain ⟨_, _, larger, upper⟩ := WideReserve.requestBytes room positive plan
      rw [← size] at larger
      have spare := fresh q rfl
      have ok := ByteReserve.reallocatedView valid larger upper q
      let target := next * stride.toNat
      let c := b.reallocated target q
      have capLive : (cap.toNat = 0) ↔ b.bytes.length = 0 := by
        have p : stride.toNat ≠ 0 := fun e => positive (BitVec.eq_of_toNat_eq e)
        simp [size, Nat.mul_eq_zero, p]
      refine ⟨put (retire h b) q (some c.bytes), c, ?_, ?_, ok.1, rfl, ?_, rfl, ?_, ?_, ?_, ?_⟩
      · dsimp only [purchase]
        simp only [capLive, ← size]
        exact transfer_bytes h b target q valid owned spare larger
      · exact fun _ => ⟨q, rfl, by simp [put]⟩
      · change (b.reallocated (next * stride.toNat) q).bytes.length = next * stride.toNat
        rw [ByteReserve.copyBytes valid larger, List.length_append, List.length_replicate]
        omega
      · change (b.reallocated (next * stride.toNat) q).bytes.take b.len = _
        rw [ByteReserve.copyBytes valid larger, List.take_append_of_le_length valid.1]
      · intro bad
        contradiction
      · intro i old _
        exact released h b q i _ owned spare old
      · intro i old ne
        exact frame h b q i _ old (fun eq => ne (by subst i; rfl))

-- These controls use the event semantics independently of the return flag.
private def sample : Heap := put (fun _ => none) 7 (some [10, 20])

theorem faults :
    replay sample [.alloc 4 (some 7)] = none ∧
    replay sample [.alloc 4 (some 9), .copy 7 9 3] = none ∧
    replay sample [.alloc 4 (some 9), .release 7, .copy 7 9 2] = none ∧
    replay sample [.release 7, .release 7] = none ∧
    replay sample [.copy 7 7 1] = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

run_cmd do
  checkNativeProofAxioms ``transfer_bytes
  checkNativeProofAxioms ``released
  checkNativeProofAxioms ``frame
  checkNativeProofAxioms ``sound
  checkNativeProofAxioms ``faults

end NativeProof.GrowHeap
