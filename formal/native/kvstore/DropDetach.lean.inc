import DropCallers
import DetachedChain
import StackStore

/-!
Successful undo takes the old head's next pointer before dropping the
head. Decode the three words immediately before the argument move.
The caller owns an eight-byte slot inside its frame at SP + 192.
-/
namespace NativeProof.DropDetach
open DropCode DropMemory DropMachine DropExecution DropSafety DropImage DropCallers

def words : List Word := @detach@
def undo : Site := external[4]'(by decide)

def offset (w : Word) : Nat := ((w >>> 10) &&& 4095).toNat * 8

-- LDR X8, [X20, #u] / STR XZR, [X20, #v] / STR X8, [SP, #w].
def decodeStores : List Word → Option (Nat × Nat × Nat)
  | [a, b, c] => do
    guard (a &&& 0xffc003ff = 0xf9400288)
    guard (b &&& 0xffc003ff = 0xf900029f)
    guard (c &&& 0xffc003ff = 0xf90003e8)
    return (offset a, offset b, offset c)
  | _ => none

theorem decoded :
    undo.pc = 0x1000008dc ∧ route undo = some (.direct 20 20) ∧
    decodeStores words = some (56, 56, 192) := by decide +kernel

def destination (sp : Nat) : Block := ⟨sp + 192, 8⟩

def handoff (code : List Word) (k : Saved) (mem : Memory) : Option (Nat × Memory) := do
  let (u, v, w) ← decodeStores code
  let tail ← load mem (k.r20 + u) 8
  let zeroed : Memory := fun a =>
    if k.r20 + v ≤ a ∧ a < k.r20 + v + 8 then some 0 else mem a
  return (tail, StackStore.write zeroed (k.sp + w) tail)

private theorem keep {mem : Memory} {ns : List Node} {frame : List Block} {sp : Nat}
    (h : Owned mem ns frame) (dest : destination sp ∈ frame) (value : Nat) :
    Owned (StackStore.write mem (sp + 192) value) ns frame ∧
    ∀ b ∈ allocations ns, ∀ i < b.size,
      StackStore.write mem (sp + 192) value (b.base + i) = mem (b.base + i) := by
  suffices agree : ∀ b ∈ allocations ns, ∀ i < b.size,
      StackStore.write mem (sp + 192) value (b.base + i) = mem (b.base + i) from
    ⟨⟨h.valid, DetachedChain.transfer h.linked agree, h.layout⟩, agree⟩
  intro b hb i hi
  apply StackStore.outside
  rcases (List.pairwise_append.mp h.layout.separate).2.2 b hb _ dest with before | after
  · exact .inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi b.base) before)
  · exact .inr (Nat.le_trans after (Nat.le_add_right _ _))

-- The tail and its buffers stay live across the caller's free of X20.
-- X8 at the call contains the tail address. Its later value is volatile.
theorem successful (w : World) (k : Saved) (n : Node) (ns : List Node)
    (frame : List Block) (root : k.r20 = n.ptr)
    (h : Owned w.mem (n :: ns) (destination k.sp :: frame))
    (room : StackOK k.sp 32 (allocations (n :: ns) ++ destination k.sp :: frame)) :
    ∃ post : Memory,
      handoff words k w.mem = some (head ns, post) ∧
      n.ptr + 56 + 8 ≤ 2^64 ∧ k.sp + 192 + 8 ≤ 2^64 ∧
      load post (k.sp + 192) 8 = some (head ns) ∧
      Owned post ns (destination k.sp :: frame) ∧
      Returns linked { w with mem := post } false [n]
        (allocations ns ++ destination k.sp :: frame) k (head ns) (callerLink undo.pc)
        32 (frees (nodeEvents n [])) ∧
      Safe post (allocations [n]) (nodeEvents n [] ++ [.free n.ptr])
        (allocations ns ++ destination k.sp :: frame) ∧
      ∀ b ∈ allocations ns, b.base ∉ frees (nodeEvents n [] ++ [.free n.ptr]) ∧
        ∀ i < b.size, post (b.base + i) = w.mem (b.base + i) := by
  have fields : Fields w.mem n (head ns) ∧ Linked w.mem ns := h.linked
  have fits : head ns < 2^64 := by
    cases ns with
    | nil => decide
    | cons m ms => exact (h.valid m (by simp)).ptrFits
  let post := StackStore.write (DetachedChain.clear w.mem n.ptr) (k.sp + 192) (head ns)
  have slotFits : k.sp + 192 + 8 ≤ 2^64 :=
    (h.layout.bounded (destination k.sp) (by simp)).2.2
  have step : handoff words k w.mem = some (head ns, post) := by
    unfold handoff
    rw [decoded.2.2, root]
    simp only [Option.bind_eq_bind, Option.bind_some, fields.1.nextPtr]
    rfl
  obtain ⟨single, tail⟩ := DetachedChain.detach h
  have first := (keep single (sp := k.sp) (by simp) (head ns)).1
  obtain ⟨rest, same⟩ := keep tail (.head _) (head ns)
  have stack : StackOK k.sp 32 (allocations [n] ++ (allocations ns ++ destination k.sp :: frame)) := by
    refine ⟨room.1, room.2.1, room.2.2.1, fun b hb => room.2.2.2 b ?_⟩
    simp only [allocations, List.mem_append, List.not_mem_nil, or_false] at hb ⊢
    rcases hb with (a | a) | (a | a)
    · exact .inl (.inl (.inl a))
    · exact .inl (.inr a)
    · exact .inl (.inl (.inr a))
    · exact .inr a
  have site : undo ∈ external := List.getElem_mem _
  have plan : (route undo).bind owner = some (20, 20) := by rw [decoded.2.1]; rfl
  have arg : readSaved k (fun _ => 0) 20 = n.ptr := root
  obtain ⟨returns, safe⟩ := callerRelease undo site 20 20 plan { w with mem := post }
    n [] _ first k _ (head ns) arg stack
  rw [arg] at safe
  refine ⟨post, step, DetachedChain.storeFits h, slotFits, StackStore.read_back _ _ _ fits,
    rest, returns, safe, ?_⟩
  intro b hb
  have live := List.mem_append_left (destination k.sp :: frame) hb
  exact ⟨(safe.framePreserved b live).1, fun i hi =>
    (same b hb i hi).trans (DetachedChain.unchanged h b live i hi)⟩

-- If the zero store were omitted, even a correctly saved pointer
-- would refer to a freed node for every nonempty tail.
theorem withoutClear {mem : Memory} {n m : Node} {ns : List Node} {sp : Nat}
    {frame : List Block} (h : Owned mem (n :: m :: ns) (destination sp :: frame)) :
    let post := StackStore.write mem (sp + 192) m.ptr
    load post (sp + 192) 8 = some m.ptr ∧
    Safe post (allocations (n :: m :: ns)) (events (n :: m :: ns)) (destination sp :: frame) ∧
    m.ptr ∈ frees (events (n :: m :: ns)) := by
  have ok := boxSafe (keep h (.head _) m.ptr).1
  refine ⟨StackStore.read_back _ _ _ (h.valid m (by simp)).ptrFits, ok, ?_⟩
  rw [ok.exactFrees]
  simp [allocations, nodeBlock]

theorem changedStores :
    decodeStores (words.set 1 0xf9000e9f) = some (56, 24, 192) ∧
    decodeStores (words.set 2 0xf90067e8) = some (56, 56, 200) ∧
    decodeStores (words.set 1 0xf9001e88) = none := by decide +kernel

-- The three visits have the same incoming records. The first two
-- captures after each cut are the separated head and the later tail.
def before : List Nat := @before@
def first : Capture := snapshots[0]'(by decide)
def later : Capture := snapshots[1]'(by decide)
def oldHead : Node := first.info.nodes[0]'(by decide)
def remaining := later.info.nodes
def sp := first.info.sp
def blocks := allocations (oldHead :: remaining) ++ [destination sp]
def incoming := memory ((oldHead :: remaining).zip before)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem visits :
    (∀ i ∈ [0, 27, 28], calls[i]? = some [0, 1, 2]) ∧
    first.info.nodes.length = 1 ∧ remaining.length = 2 ∧
    before = first.raw.map (fun d => d + (head remaining <<< (8 * 56))) ++ later.raw ∧
    (∀ n ∈ oldHead :: remaining, fits n) ∧
    (∀ b ∈ blocks, 0 < b.base ∧ 0 < b.size ∧ b.base + b.size ≤ 2^64) ∧
    blocks.Pairwise Apart ∧ StackOK sp 32 blocks ∧
    matchesChain incoming (oldHead :: remaining) = true := by decide +kernel

theorem atVisits (k : Saved) (entry : k.sp = sp) (root : k.r20 = oldHead.ptr)
    (clobber : CPU → Volatile) :
    ∃ post, handoff words k incoming = some (head remaining, post) ∧
      load post (sp + 192) 8 = some (head remaining) ∧
      Owned post remaining [destination sp] ∧
      Returns linked ⟨post, clobber⟩ false [oldHead] (allocations remaining ++ [destination sp])
        k (head remaining) (callerLink undo.pc) 32 first.info.freed ∧
      Safe post (allocations [oldHead]) (nodeEvents oldHead [] ++ [.free oldHead.ptr])
        (allocations remaining ++ [destination sp]) ∧
      ∀ b ∈ allocations remaining, b.base ∉ frees (nodeEvents oldHead [] ++ [.free oldHead.ptr]) ∧
        ∀ i < b.size, post (b.base + i) = incoming (b.base + i) := by
  obtain ⟨_, _, _, _, valid, bound, apart, room, fields⟩ := visits
  have owned : Owned incoming (oldHead :: remaining) [destination sp] := by
    refine ⟨?_, captured _ _ fields, ⟨bound, apart⟩⟩
    intro n hn
    obtain ⟨a, b, c, d, e, f, g⟩ := valid n hn
    exact ⟨a, b, c, d, e, f, g⟩
  have slot := entry.symm
  rw [slot] at owned
  unfold blocks at room
  rw [slot] at room
  obtain ⟨post, moved, _, _, saved, live, returned, safe, same⟩ :=
    successful ⟨incoming, clobber⟩ k oldHead remaining [] root owned room
  rw [slot]
  exact ⟨post, moved, saved, live, returned, safe, same⟩

run_cmd do
  checkNativeProofAxioms ``visits
  checkNativeProofAxioms ``atVisits
  checkNativeProofAxioms ``decoded
  checkNativeProofAxioms ``successful
  checkNativeProofAxioms ``withoutClear
  checkNativeProofAxioms ``changedStores

end NativeProof.DropDetach
