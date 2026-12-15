import DropExecution

/-!
Composition for the two entry points. A box call frees the root if
present. A direct node call borrows a nonempty root and frees its
contents. The caller can retain arbitrary disjoint surrounding blocks.
-/
namespace NativeProof.DropSafety
open DropCode DropMemory DropMachine DropExecution

def peakBytes (box : Bool) (ns : List Node) :=
  if box then boxBytes ns else 32 * ns.length

def trace (box : Bool) (ns : List Node) :=
  match box, ns with
  | false, n :: tail => nodeEvents n tail
  | _, _ => events ns

def released (box : Bool) (ns : List Node) :=
  match box, ns with
  | false, n :: tail => contents n tail
  | _, _ => allocations ns

def retained (box : Bool) (ns : List Node) (frame : List Block) :=
  match box, ns with
  | false, n :: _ => nodeBlock n :: frame
  | _, _ => frame

-- Private stack frames are separate from the caller's live storage,
-- including any unboxed root above the current SP.
def StackOK (sp size : Nat) (blocks : List Block) : Prop :=
  size ≤ sp ∧ sp < 2^64 ∧ sp % 16 = 0 ∧
    ∀ b ∈ blocks, b.base + b.size ≤ sp - size ∨ sp ≤ b.base

def slot (sp i : Nat) : Block := ⟨sp - 32 * (i + 1), 32⟩

theorem frameBounds {sp size : Nat} {bs : List Block} (ok : StackOK sp size bs)
    (i : Nat) (used : 32 * (i + 1) ≤ size) :
    (slot sp i).base % 16 = 0 ∧ sp - size ≤ (slot sp i).base ∧
    (slot sp i).base + 32 ≤ sp ∧ (slot sp i).base + 32 < 2^64 ∧
    ∀ b ∈ bs, Apart (slot sp i) b := by
  obtain ⟨room, fits, aligned, sep⟩ := ok
  have alignedSlot : (sp - 32 * (i + 1)) % 16 = 0 := by omega
  have lower : sp - size ≤ sp - 32 * (i + 1) := Nat.sub_le_sub_left used _
  have upper : sp - 32 * (i + 1) + 32 ≤ sp := by omega
  refine ⟨alignedSlot, lower, upper, Nat.lt_of_le_of_lt upper fits, ?_⟩
  intro b mem
  rcases sep b mem with before | after
  · exact Or.inr (Nat.le_trans before lower)
  · exact Or.inl (Nat.le_trans upper after)

theorem frameSeparation (sp i j : Nat) (order : i < j) (room : 32 * (j + 1) ≤ sp) :
    Apart (slot sp i) (slot sp j) := by
  apply Or.inr
  change sp - 32 * (j + 1) + 32 ≤ sp - 32 * (i + 1)
  omega

-- The path is evaluated using the decoded bytes, with the concrete
-- incoming values for the volatile and callee-saved registers.
structure Returns (im : Image) (w : World) (box : Bool) (ns : List Node) (frame : List Block)
    (k : Saved) (tmp lr : Nat) (peak : Nat) (freed : List Addr) : Prop where
  path : ∃ code out, decodeImage im = some code ∧
    Reaches w code ⟨if box then 0 else 11, k, ⟨head ns, tmp, lr⟩, k.sp⟩
      ⟨lr, k, out, k.sp - peak⟩ (trace box ns)
  memory : Safe w.mem (released box ns) (trace box ns) (retained box ns frame)
  order : frees (trace box ns) = freed
  distinct : freed.Nodup
  stack : StackOK k.sp peak (allocations ns ++ frame)

theorem verified {im : Image} (image : decodeImage im = some body)
    (w : World) (box : Bool) (ns : List Node) (frame : List Block)
    (owned : Owned w.mem ns frame) (input : box = true ∨ ns ≠ [])
    (k : Saved) (tmp lr : Nat)
    (stack : StackOK k.sp (peakBytes box ns) (allocations ns ++ frame)) :
    Returns im w box ns frame k tmp lr (peakBytes box ns) (frees (trace box ns)) := by
  have safe : Safe w.mem (released box ns) (trace box ns) (retained box ns frame) := by
    cases box with
    | true => exact boxSafe owned
    | false =>
      cases ns with
      | nil => simp at input
      | cons n ns => exact nodeSafe owned
  refine ⟨?_, safe, rfl, safe.noDoubleFree, stack⟩
  cases box with
  | true =>
    obtain ⟨out, path⟩ := boxSteps w ns owned.valid owned.linked k tmp lr stack.1
    exact ⟨body, out, image, path⟩
  | false =>
    cases ns with
    | nil => simp at input
    | cons n ns =>
      obtain ⟨out, path⟩ := nodeSteps w n ns owned.valid owned.linked k tmp lr k.sp stack.1
      rw [Nat.min_eq_right (Nat.sub_le _ _)] at path
      exact ⟨body, out, image, path⟩

-- Closed checks on the actual observed input addresses. Linked supplies
-- only the correspondence between the field loads and the memory image.
structure Snapshot where
  box : Bool
  nodes : List Node
  sp : Nat
  peak : Nat
  freed : List Addr

def fits (n : Node) :=
  0 < n.ptr ∧ n.ptr < 2^64 ∧ n.key < 2^64 ∧ n.keyCap < 2^64 ∧
    n.tag < 256 ∧ n.value < 2^64 ∧ n.valueCap < 2^64

instance (n : Node) : Decidable (fits n) := by unfold fits; infer_instance
instance (b c : Block) : Decidable (Apart b c) := by unfold Apart; infer_instance
instance (sp size : Nat) (bs : List Block) : Decidable (StackOK sp size bs) := by
  unfold StackOK
  infer_instance

def accepted (s : Snapshot) : Prop :=
  (s.box = true ∨ s.nodes ≠ []) ∧ (∀ n ∈ s.nodes, fits n) ∧
  (∀ b ∈ allocations s.nodes, 0 < b.base ∧ 0 < b.size ∧ b.base + b.size ≤ 2^64) ∧
  (allocations s.nodes).Pairwise Apart ∧
  s.peak = peakBytes s.box s.nodes ∧ s.freed = frees (trace s.box s.nodes) ∧
  StackOK s.sp s.peak (allocations s.nodes)

instance (s : Snapshot) : Decidable (accepted s) := by unfold accepted; infer_instance

theorem observed {im : Image} (image : decodeImage im = some body)
    (s : Snapshot) (checked : accepted s) (w : World) (fields : Linked w.mem s.nodes)
    (k : Saved) (tmp lr : Nat) (entry : k.sp = s.sp) :
    Returns im w s.box s.nodes [] k tmp lr s.peak s.freed := by
  obtain ⟨input, bound, region, apart, peak, releasedInOrder, stack⟩ := checked
  have valid : Valid s.nodes := by
    intro n mem
    obtain ⟨a, b, c, d, e, f, g⟩ := bound n mem
    exact ⟨a, b, c, d, e, f, g⟩
  have layout : Layout (allocations s.nodes ++ []) := by
    rw [List.append_nil]
    exact ⟨region, apart⟩
  rw [peak, releasedInOrder]
  apply verified image w _ _ _ ⟨valid, fields, layout⟩ input
  simpa only [entry, peak, List.append_nil] using stack

run_cmd do
  checkNativeProofAxioms ``frameBounds
  checkNativeProofAxioms ``frameSeparation
  checkNativeProofAxioms ``verified
  checkNativeProofAxioms ``observed

end NativeProof.DropSafety
