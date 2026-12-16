import audit.NativeProof.AxiomCheck

/-!
The kvstore history destructor only reads the active fields of a 72-byte
node. Uninitialized bytes are absent from the little-endian memory image.
Free retires an allocation without changing the bytes of other live blocks.
The ABI, stack operations and the implementation of free are external.
-/
namespace NativeProof.DropMemory

abbrev Addr := Nat
abbrev Memory := Addr → Option UInt8

def load (mem : Memory) (addr width : Nat) : Option Nat :=
  match width with
  | 0 => some 0
  | k + 1 => do
    let lo ← mem addr
    let hi ← load mem (addr + 1) k
    return lo.toNat + 256 * hi

inductive Event where
  | read (base offset width value : Nat)
  | free (ptr : Nat)
  deriving DecidableEq, Repr

structure Node where
  ptr : Nat
  key : Nat
  keyCap : Nat
  tag : Nat
  value : Nat
  valueCap : Nat
  deriving DecidableEq, Repr

structure Node.Valid (n : Node) : Prop where
  positive : 0 < n.ptr
  ptrFits : n.ptr < 2^64
  keyFits : n.key < 2^64
  keyCapFits : n.keyCap < 2^64
  tagFits : n.tag < 256
  valueFits : n.value < 2^64
  valueCapFits : n.valueCap < 2^64

def Valid (ns : List Node) : Prop := ∀ n ∈ ns, n.Valid

def head : List Node → Nat
  | [] => 0
  | n :: _ => n.ptr

theorem headZero {ns : List Node} (h : Valid ns) : head ns = 0 ↔ ns = [] := by
  cases ns with
  | nil => simp [head]
  | cons n ns => simp [head, Nat.ne_of_gt (h n (by simp)).positive]

structure Fields (mem : Memory) (n : Node) (next : Nat) : Prop where
  keyCap : load mem (n.ptr + 16) 8 = some n.keyCap
  key : n.keyCap ≠ 0 → load mem (n.ptr + 0) 8 = some n.key
  tag : load mem (n.ptr + 24) 1 = some n.tag
  valueCap : n.tag ≠ 0 → load mem (n.ptr + 48) 8 = some n.valueCap
  value : n.tag ≠ 0 → n.valueCap ≠ 0 → load mem (n.ptr + 32) 8 = some n.value
  nextPtr : load mem (n.ptr + 56) 8 = some next

def Linked (mem : Memory) : List Node → Prop
  | [] => True
  | n :: ns => Fields mem n (head ns) ∧ Linked mem ns

def localEvents (n : Node) (next : Nat) : List Event :=
  [.read n.ptr 16 8 n.keyCap] ++
  (if n.keyCap = 0 then [] else [.read n.ptr 0 8 n.key, .free n.key]) ++
  [.read n.ptr 24 1 n.tag] ++
  (if n.tag = 0 then [] else [.read n.ptr 48 8 n.valueCap] ++
    (if n.valueCap = 0 then [] else [.read n.ptr 32 8 n.value, .free n.value])) ++
  [.read n.ptr 56 8 next]

def events : List Node → List Event
  | [] => []
  | n :: ns => localEvents n (head ns) ++ events ns ++ [.free n.ptr]

def nodeEvents (n : Node) (ns : List Node) := localEvents n (head ns) ++ events ns

structure Block where
  base : Addr
  size : Nat
  deriving DecidableEq, Repr

def nodeBlock (n : Node) : Block := ⟨n.ptr, 72⟩

-- Allocation sizes, including vector slack, are independent of byte contents.
-- The list enumerates a footprint in destruction order, not address order.
def buffer (p cap : Nat) : List Block :=
  if cap = 0 then [] else [⟨p, cap⟩]

def buffers (n : Node) : List Block :=
  buffer n.key n.keyCap ++ (if n.tag = 0 then [] else buffer n.value n.valueCap)

def allocations : List Node → List Block
  | [] => []
  | n :: ns => buffers n ++ allocations ns ++ [nodeBlock n]

def contents (n : Node) (ns : List Node) := buffers n ++ allocations ns

def Apart (b c : Block) : Prop :=
  b.base + b.size ≤ c.base ∨ c.base + c.size ≤ b.base

structure Layout (blocks : List Block) : Prop where
  bounded : ∀ b ∈ blocks, 0 < b.base ∧ 0 < b.size ∧ b.base + b.size ≤ 2^64
  separate : blocks.Pairwise Apart

structure Owned (mem : Memory) (ns : List Node) (frame : List Block) : Prop where
  valid : Valid ns
  linked : Linked mem ns
  layout : Layout (allocations ns ++ frame)

variable {mem : Memory} {n : Node} {ns : List Node} {frame : List Block}

-- Read checks a currently live block. A successful byte load cannot be
-- justified by choosing a value for padding or for a previously freed block.
structure Readable (mem : Memory) (live : List Block) (base off width value : Nat) : Prop where
  liveNode : (⟨base, 72⟩ : Block) ∈ live
  positive : 0 < width
  fits : off + width ≤ 72
  noWrap : base + off + width ≤ 2^64
  actual : load mem (base + off) width = some value

private theorem loaded {a w v : Nat} (h : load mem a w = some v) :
    ∀ i < w, ∃ byte, mem (a + i) = some byte := by
  induction w generalizing a v with
  | zero => simp
  | succ w ih =>
    cases lo : mem a with
    | none => simp [load, lo] at h
    | some b =>
      cases hi : load mem (a + 1) w with
      | none => simp [load, lo, hi] at h
      | some rest =>
        intro i hi'
        cases i with
        | zero => exact ⟨b, lo⟩
        | succ i =>
          rw [show a + (i + 1) = a + 1 + i by omega]
          exact ih hi i (by omega)

theorem Readable.bytes {b off w v : Nat} (h : Readable mem frame b off w v) (i : Nat)
    (hi : i < w) : b + off + i < b + 72 ∧ b + off + i < 2^64 ∧
                   ∃ byte, mem (b + off + i) = some byte := by
  have := h.fits
  have := h.noWrap
  exact ⟨by omega, by omega, loaded h.actual i hi⟩

-- Only the set of live blocks changes. The immutable image is observable
-- through Readable only. Free can remove a block at any position.
inductive Replay (mem : Memory) : List Block → List Event → List Block → Prop
  | done {live} : Replay mem live [] live
  | read {live rest final b off w v} :
    Readable mem live b off w v → Replay mem live rest final →
    Replay mem live (.read b off w v :: rest) final
  | free {live rest final} (b : Block) :
    b ∈ live → Replay mem (live.erase b) rest final →
    Replay mem live (.free b.base :: rest) final

variable {live middle final : List Block} {xs ys : List Event}

theorem Replay.append (left : Replay mem live xs middle) (right : Replay mem middle ys final) :
    Replay mem live (xs ++ ys) final := by
  induction left with
  | done => exact right
  | read ok _ ih => exact .read ok (ih right)
  | free b ok _ ih => exact .free b ok (ih right)

-- At an arbitrary read, recover the live heap after exactly the preceding
-- events. Readable.bytes then applies to every byte of that load.
theorem Replay.readAt {p off w v : Nat}
    (h : Replay mem live (xs ++ .read p off w v :: ys) final) :
    ∃ current, Replay mem live xs current ∧ Readable mem current p off w v ∧
      Replay mem current ys final := by
  induction xs generalizing live with
  | nil =>
    cases h with
    | read ok tail => exact ⟨_, .done, ok, tail⟩
  | cons e xs ih =>
    cases h with
    | read ok tail =>
      obtain ⟨current, before, hit, after⟩ := ih tail
      exact ⟨current, .read ok before, hit, after⟩
    | free b ok tail =>
      obtain ⟨current, before, hit, after⟩ := ih tail
      exact ⟨current, .free b ok before, hit, after⟩

private theorem release (b : Block) (live : List Block) :
    Replay mem (b :: live) [.free b.base] live :=
  .free b (by simp) (by simpa using (Replay.done (live := live) (mem := mem)))

def frees (trace : List Event) : List Addr :=
  trace.filterMap fun
    | .read .. => none
    | .free p => some p

theorem Layout.distinct (h : Layout live) : (live.map Block.base).Nodup := by
  apply List.pairwise_map.mpr
  apply h.separate.imp_of_mem
  intro a b ha hb apart
  intro same
  rcases apart with hab | hba
  · exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (h.bounded a ha).2.1) hab)) same
  · exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (h.bounded b hb).2.1) hba)) same.symm

structure Safe (mem : Memory) (released : List Block) (trace : List Event)
    (kept : List Block) : Prop where
  layout : Layout (released ++ kept)
  replay : Replay mem (released ++ kept) trace kept
  exactFrees : frees trace = released.map Block.base

theorem Safe.noDoubleFree (h : Safe mem live xs final) : (frees xs).Nodup := by
  rw [h.exactFrees]
  exact (List.nodup_append.mp (List.map_append ▸ h.layout.distinct)).1

theorem Safe.framePreserved (h : Safe mem live xs final) (b : Block) (hb : b ∈ final) :
    b.base ∉ frees xs ∧ ∀ c ∈ live, Apart c b := by
  rw [h.exactFrees]
  have separate := (List.pairwise_append.mp h.layout.separate).2.2
  refine ⟨?_, fun c hc => separate c hc b hb⟩
  intro bad
  have distinct := h.layout.distinct
  rw [List.map_append] at distinct
  exact (List.nodup_append.mp distinct).2.2 _ bad _ (List.mem_map_of_mem hb) rfl

private theorem localFrees (n : Node) (next : Nat) :
    frees (localEvents n next) = (buffers n).map Block.base := by
  unfold localEvents buffers buffer
  by_cases hk : n.keyCap = 0 <;> by_cases ht : n.tag = 0 <;> by_cases hv : n.valueCap = 0 <;>
    simp [frees, hk, ht, hv]

private theorem allFrees (ns : List Node) :
    frees (events ns) = (allocations ns).map Block.base := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have key := localFrees n (head ns)
    unfold frees at key ih ⊢
    simp [events, allocations, key, ih, nodeBlock]

private theorem oneRead {off w v : Nat} (present : nodeBlock n ∈ live)
    (bound : n.ptr + 72 ≤ 2^64) (positive : 0 < w) (fits : off + w ≤ 72)
    (actual : load mem (n.ptr + off) w = some v) :
    Replay mem live [.read n.ptr off w v] live :=
  .read ⟨present, positive, fits, by omega, actual⟩ .done

-- Each vector reads capacity first. At zero capacity even the address
-- field may be uninitialized and there is no allocation to release.
private theorem vectorReplay {p cap atPtr atCap : Nat} (present : nodeBlock n ∈ frame)
    (bound : n.ptr + 72 ≤ 2^64) (pfit : atPtr + 8 ≤ 72) (cfit : atCap + 8 ≤ 72)
    (hc : load mem (n.ptr + atCap) 8 = some cap)
    (hp : cap ≠ 0 → load mem (n.ptr + atPtr) 8 = some p) :
    Replay mem (buffer p cap ++ frame) ([.read n.ptr atCap 8 cap] ++
      (if cap = 0 then [] else [.read n.ptr atPtr 8 p, .free p])) frame := by
  have active : nodeBlock n ∈ buffer p cap ++ frame := List.mem_append_right _ present
  apply Replay.append (oneRead active bound (by decide) cfit hc)
  by_cases h : cap = 0
  · simp only [buffer, if_pos h, List.nil_append]
    exact .done
  · have first := oneRead active bound (by decide) pfit (hp h)
    simp only [buffer, if_neg h, List.singleton_append] at first ⊢
    exact first.append (release ⟨p, cap⟩ frame)

private theorem localReplay {next : Nat} (present : nodeBlock n ∈ frame)
    (bound : n.ptr + 72 ≤ 2^64) (fields : Fields mem n next) :
    Replay mem (buffers n ++ frame) (localEvents n next) frame := by
  let vals := if n.tag = 0 then [] else buffer n.value n.valueCap
  have value : Replay mem (vals ++ frame)
      (if n.tag = 0 then [] else [.read n.ptr 48 8 n.valueCap] ++
        (if n.valueCap = 0 then [] else [.read n.ptr 32 8 n.value, .free n.value])) frame := by
    by_cases h : n.tag = 0
    · simp only [vals, if_pos h, List.nil_append]
      exact .done
    · simp only [vals, if_neg h]
      exact vectorReplay present bound (by decide) (by decide) (fields.valueCap h) (fields.value h)
  have active : nodeBlock n ∈ vals ++ frame := List.mem_append_right _ present
  have key := vectorReplay active bound (atPtr := 0) (atCap := 16) (by decide) (by decide)
    fields.keyCap fields.key
  have tag := oneRead active bound (off := 24) (w := 1) (by decide) (by decide) fields.tag
  have nextPtr := oneRead present bound (off := 56) (w := 8) (by decide) (by decide) fields.nextPtr
  simpa only [localEvents, buffers, vals, List.append_assoc] using
    ((key.append tag).append value).append nextPtr

private theorem nodeLive (hn : n ∈ ns) : nodeBlock n ∈ allocations ns := by
  induction ns with
  | nil => contradiction
  | cons m ms ih =>
    rcases List.mem_cons.mp hn with rfl | h
    · simp [allocations]
    · simp [allocations, ih h]

private theorem bounds (h : Owned mem ns frame) :
    ∀ m ∈ ns, m.ptr + 72 ≤ 2^64 := by
  intro m hm
  exact (h.layout.bounded _ (List.mem_append_left _ (nodeLive hm))).2.2

private theorem replayChain (linked : Linked mem ns) (fits : ∀ m ∈ ns, m.ptr + 72 ≤ 2^64) :
    Replay mem (allocations ns ++ frame) (events ns) frame := by
  induction ns generalizing frame with
  | nil => exact .done
  | cons m ms ih =>
    change Fields mem m (head ms) ∧ Linked mem ms at linked
    have active : nodeBlock m ∈ allocations ms ++ (nodeBlock m :: frame) := by simp
    have localDrop := localReplay active (fits m (by simp)) linked.1
    have tailDrop := ih (frame := nodeBlock m :: frame) linked.2
      (fun a ha => fits a (.tail m ha))
    simpa only [allocations, events, List.append_assoc, List.singleton_append, nodeBlock] using
      (localDrop.append tailDrop).append (release (nodeBlock m) frame)

theorem boxSafe (h : Owned mem ns frame) : Safe mem (allocations ns) (events ns) frame :=
  ⟨h.layout, replayChain h.linked (bounds h), allFrees ns⟩

theorem nodeSafe (h : Owned mem (n :: ns) frame) :
    Safe mem (contents n ns) (nodeEvents n ns) (nodeBlock n :: frame) := by
  have linked : Fields mem n (head ns) ∧ Linked mem ns := h.linked
  have active : nodeBlock n ∈ allocations ns ++ (nodeBlock n :: frame) := by simp
  have localDrop := localReplay active (bounds h n (by simp)) linked.1
  have tailDrop := replayChain (frame := nodeBlock n :: frame) linked.2
    (fun a ha => bounds h a (.tail n ha))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [allocations, contents, List.append_assoc, List.singleton_append] using h.layout
  · simpa only [contents, nodeEvents, List.append_assoc] using localDrop.append tailDrop
  · have one := localFrees n (head ns)
    have rest := allFrees ns
    unfold frees at one rest ⊢
    simp [nodeEvents, contents, one, rest]

-- Even if the caller initialized every byte, inactive payload fields
-- cannot be read. This property is independent of the byte image.
inductive Active (n : Node) : Nat → Nat → Prop
  | keyCap : Active n 16 8
  | key : n.keyCap ≠ 0 → Active n 0 8
  | tag : Active n 24 1
  | valueCap : n.tag ≠ 0 → Active n 48 8
  | value : n.tag ≠ 0 → n.valueCap ≠ 0 → Active n 32 8
  | nextPtr : Active n 56 8

variable {p off w v : Nat}

private theorem localActive {next : Nat} (h : Event.read p off w v ∈ localEvents n next) :
    p = n.ptr ∧ Active n off w := by
  simp only [localEvents, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · cases List.mem_singleton.mp h
    exact ⟨rfl, .keyCap⟩
  · split at h
    · contradiction
    · rename_i hk
      rcases List.mem_cons.mp h with h | h
      · cases h
        exact ⟨rfl, .key hk⟩
      · simp at h
  · cases List.mem_singleton.mp h
    exact ⟨rfl, .tag⟩
  · split at h
    · contradiction
    · rename_i ht
      rcases List.mem_append.mp h with h | h
      · cases List.mem_singleton.mp h
        exact ⟨rfl, .valueCap ht⟩
      · split at h
        · contradiction
        · rename_i hv
          rcases List.mem_cons.mp h with h | h
          · cases h
            exact ⟨rfl, .value ht hv⟩
          · simp at h
  · cases List.mem_singleton.mp h
    exact ⟨rfl, .nextPtr⟩

theorem activeRead (h : Event.read p off w v ∈ events ns) :
    ∃ m ∈ ns, p = m.ptr ∧ Active m off w := by
  induction ns with
  | nil => contradiction
  | cons m ms ih =>
    simp only [events, List.mem_append] at h
    rcases h with (h | h) | h
    · exact ⟨m, .head _, localActive h⟩
    · obtain ⟨a, ha, good⟩ := ih h
      exact ⟨a, .tail _ ha, good⟩
    · simp at h

private theorem sameNode {a b : Node} (d : ((allocations ns).map Block.base).Nodup)
    (ha : a ∈ ns) (hb : b ∈ ns) (eq : a.ptr = b.ptr) : a = b := by
  induction ns with
  | nil => contradiction
  | cons m ms ih =>
    simp only [allocations, List.map_append] at d
    obtain ⟨prev, _, diff⟩ := List.nodup_append.mp d
    have apart : ∀ c ∈ ms, c.ptr ≠ m.ptr := by
      intro c hc
      have hit : c.ptr ∈ (allocations ms).map Block.base :=
        List.mem_map_of_mem (f := Block.base) (nodeLive hc)
      exact diff _ (List.mem_append_right _ hit) _ (by simp [nodeBlock])
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (apart b hb' eq.symm).elim
    · exact (apart a ha' eq).elim
    · exact ih (List.nodup_append.mp prev).2.1 ha' hb'

theorem Owned.active (h : Owned mem ns frame) (hn : n ∈ ns)
    (read : Event.read n.ptr off w v ∈ events ns) : Active n off w := by
  obtain ⟨m, hm, eq, ok⟩ := activeRead read
  have distinct := h.layout.distinct
  rw [List.map_append] at distinct
  rw [sameNode (List.nodup_append.mp distinct).1 hn hm eq]
  exact ok

theorem Owned.nodeActive (h : Owned mem (n :: ns) frame) {m : Node} (hm : m ∈ n :: ns)
    (read : Event.read m.ptr off w v ∈ nodeEvents n ns) : Active m off w :=
  h.active hm (List.mem_append_left _ read)

-- A real footprint with an empty key and no value. Only the capacity,
-- discriminant and null link exist in memory. Replacing the first offset
-- 16 by 48 still stays inside the allocation but reads uninitialized bytes.
def emptyNode : Node := ⟨4096, 0, 0, 0, 0, 0⟩

def sparseImage (a : Addr) : Option UInt8 :=
  if (4112 ≤ a ∧ a ≤ 4120) ∨ (4152 ≤ a ∧ a ≤ 4159) then some 0 else none

private theorem sparseOwned : Owned sparseImage [emptyNode] [] := by
  constructor
  · intro m hm
    cases List.mem_singleton.mp hm
    constructor <;> decide
  · change Fields sparseImage emptyNode 0 ∧ True
    refine ⟨?_, trivial⟩
    constructor <;> decide
  · change Layout [nodeBlock emptyNode]
    constructor
    · intro b hb
      cases List.mem_singleton.mp hb
      decide
    · exact List.pairwise_singleton _ _

theorem alteredOffset :
    Safe sparseImage (allocations [emptyNode]) (events [emptyNode]) [] ∧
    ¬ Replay sparseImage (allocations [emptyNode])
      (.read 4096 48 8 0 :: (events [emptyNode]).tail) [] := by
  refine ⟨boxSafe sparseOwned, ?_⟩
  intro bad
  cases bad with
  | read ok _ =>
    have missing : load sparseImage (4096 + 48) 8 = none := by decide
    have : (none : Option Nat) = some 0 := missing.symm.trans ok.actual
    contradiction

run_cmd do
  checkNativeProofAxioms ``headZero
  checkNativeProofAxioms ``Readable.bytes
  checkNativeProofAxioms ``Replay.readAt
  checkNativeProofAxioms ``Safe.noDoubleFree
  checkNativeProofAxioms ``Safe.framePreserved
  checkNativeProofAxioms ``boxSafe
  checkNativeProofAxioms ``nodeSafe
  checkNativeProofAxioms ``Owned.active
  checkNativeProofAxioms ``Owned.nodeActive
  checkNativeProofAxioms ``alteredOffset

end NativeProof.DropMemory
