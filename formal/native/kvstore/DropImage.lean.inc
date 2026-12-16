import DropSafety

/-!
Concrete words and observations from one independently verified image.
A symbol address, an import binding or a call observation is an input,
never a rule for accepting an instruction.
-/
namespace NativeProof.DropImage
open DropCode DropMemory DropMachine DropExecution DropSafety

@image@

theorem checkedImage : decodeImage linked = some body := by decide +kernel

-- Each row carries a little-endian 72-byte dump for every node. The
-- decoder sees no bytes outside those regions. Padding and inactive
-- fields never participate in the ownership constraints.
structure Capture where
  info : Snapshot
  raw : List Nat

def memory : List (Node × Nat) → Memory
  | [], _ => none
  | (n, data) :: rest, addr =>
    if n.ptr ≤ addr ∧ addr < n.ptr + 72 then
      some (UInt8.ofNat (data >>> (8 * (addr - n.ptr))))
    else memory rest addr

def Capture.bytes (s : Capture) : Memory := memory (s.info.nodes.zip s.raw)

def matchesFields (m : Memory) (n : Node) (next : Nat) : Prop :=
  load m (n.ptr + 16) 8 = some n.keyCap ∧
  (n.keyCap ≠ 0 → load m n.ptr 8 = some n.key) ∧
  load m (n.ptr + 24) 1 = some n.tag ∧
  (n.tag ≠ 0 → load m (n.ptr + 48) 8 = some n.valueCap) ∧
  (n.tag ≠ 0 → n.valueCap ≠ 0 → load m (n.ptr + 32) 8 = some n.value) ∧
  load m (n.ptr + 56) 8 = some next

instance (m : Memory) (n : Node) (next : Nat) : Decidable (matchesFields m n next) := by
  unfold matchesFields
  infer_instance

def matchesChain (m : Memory) : List Node → Bool
  | [] => true
  | n :: ns => decide (matchesFields m n (head ns)) && matchesChain m ns

theorem captured (m : Memory) (ns : List Node) (checked : matchesChain m ns = true) :
    Linked m ns := by
  induction ns with
  | nil => trivial
  | cons n ns ih =>
    simp only [matchesChain, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨a, b, c, d, e, f⟩, rest⟩ := checked
    exact ⟨⟨a, b, c, d, e, f⟩, ih rest⟩

@calls@

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem checkedCalls :
    calls.length = 29 ∧ calls.flatten.length = 50 ∧
    (∀ i ∈ calls.flatten, i < snapshots.length) ∧
    (∀ s ∈ snapshots, accepted s.info ∧ s.info.nodes.length = s.raw.length ∧
      matchesChain s.bytes s.info.nodes = true) := by decide +kernel

-- Specialize the theorem to the actual dumped memory. Only the volatile
-- results of free and the incoming registers remain parameters here.
theorem eachCall (i : Nat) (called : i ∈ calls.flatten)
    (clobber : CPU → Volatile) (k : Saved) (tmp lr : Nat) :
    ∃ s, snapshots[i]? = some s ∧
      (k.sp = s.info.sp → Returns linked ⟨s.bytes, clobber⟩ s.info.box s.info.nodes []
        k tmp lr s.info.peak s.info.freed) := by
  have bound := checkedCalls.2.2.1 _ called
  obtain ⟨ok, _, fields⟩ := checkedCalls.2.2.2 _ (List.getElem_mem bound)
  exact ⟨snapshots[i], List.getElem?_eq_getElem bound,
    observed checkedImage _ ok ⟨_, clobber⟩ (captured _ _ fields) k tmp lr⟩

theorem anyChain (w : World) (box : Bool) (ns : List Node) (frame : List Block)
    (owned : Owned w.mem ns frame) (input : box = true ∨ ns ≠ [])
    (k : Saved) (tmp lr : Nat)
    (stack : StackOK k.sp (peakBytes box ns) (allocations ns ++ frame)) :
    Returns linked w box ns frame k tmp lr (peakBytes box ns) (frees (trace box ns)) :=
  verified checkedImage w box ns frame owned input k tmp lr stack

def patch (i : Nat) (word : Word) : Image := { linked with code := linked.code.set i word }

-- Change the stack increment, tag displacement, tail displacement,
-- recursive target or the import used by the shared stub.
theorem altered :
    decodeImage (patch 31 0xa8c34ff4) = none ∧
    decodeImage (patch 19 0x39406668) ≠ some body ∧
    decodeImage (patch 25 0xf9402273) ≠ some body ∧
    decodeImage (patch 28 0x97ffffee) ≠ some body ∧
    decodeImage { linked with veneer := linked.veneer.set 1 0xf9401e10 } = none ∧
    decodeImage { linked with binding := linked.binding + 8 } = none ∧
    decodeImage { linked with code := linked.code.dropLast } = none := by decide +kernel

-- A box containing an empty key and no saved value or tail. Returning
-- at slot 9 instead of tail-calling free leaks the only allocation, even
-- though SP and the return target still look correct to the caller.
def sample (im : Image) (steps : Nat) : Option (Nat × Nat × List Addr) := do
  let ops ← decodeImage im
  let w : World := ⟨fun _ => some 0, fun _ => ⟨0, 0, 0⟩⟩
  let s : CPU := ⟨0, ⟨1024, 0, 0, 0, []⟩, ⟨512, 0, 99⟩, 1024⟩
  let (last, es) ← run w ops s steps
  return (last.pc, last.k.sp, frees es)

theorem skippedRelease :
    sample linked 24 = some (99, 1024, [512]) ∧
    sample (patch 9 0xd65f03c0) 23 = some (99, 1024, []) := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``checkedImage
  checkNativeProofAxioms ``captured
  checkNativeProofAxioms ``checkedCalls
  checkNativeProofAxioms ``eachCall
  checkNativeProofAxioms ``anyChain
  checkNativeProofAxioms ``altered
  checkNativeProofAxioms ``skippedRelease

end NativeProof.DropImage
