import DropMachine

/-!
Follow the decoded instructions from entry to return. Low tracks the
lowest SP seen, including nested calls. Each simulated call to free is
one step, so the peak excludes the stack use inside libSystem.
-/
namespace NativeProof.DropExecution
open DropCode DropMemory DropMachine

def enter (k : Saved) (arg lr : Nat) : Saved :=
  ⟨k.sp - 32, arg, k.r20, k.sp - 32 + 16, ⟨k.r20, k.r19, some (k.fp, lr)⟩ :: k.stack⟩

def keyEvents (n : Node) : List Event :=
  [.read n.ptr 16 8 n.keyCap] ++
  (if n.keyCap = 0 then [] else [.read n.ptr 0 8 n.key, .free n.key])

def valueEvents (n : Node) : List Event :=
  [.read n.ptr 24 1 n.tag] ++
  (if n.tag = 0 then [] else [.read n.ptr 48 8 n.valueCap] ++
    (if n.valueCap = 0 then [] else [.read n.ptr 32 8 n.value, .free n.value]))

private theorem ends {w : World} {s : CPU} {pc low : Nat} {k : Saved} {es : List Event}
    (steps : Nat)
    (checked : (run w body s steps).map (fun p => (p.1.pc, p.1.k, p.1.low, p.2)) =
      some (pc, k, low, es)) :
    ∃ out, Reaches w body s ⟨pc, k, out, low⟩ es := by
  obtain ⟨⟨⟨a, b, v, c⟩, d⟩, r, eq⟩ := Option.map_eq_some_iff.mp checked
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  exact ⟨v, steps, r⟩

theorem prologue (w : World) (k : Saved) (v : Volatile) (low : Nat) (room : 32 ≤ k.sp) :
    Reaches w body ⟨11, k, v, low⟩
      ⟨15, enter k v.arg v.lr, v, min low (k.sp - 32)⟩ [] := by
  refine ⟨4, ?_⟩
  simp [run, tick, body, room, enter, guard]

theorem key (w : World) (k : Saved) (v : Volatile) (low : Nat) (n : Node) (next : Nat)
    (fields : Fields w.mem n next) (base : k.r19 = n.ptr) (ptr : v.arg = n.ptr) :
    ∃ out, Reaches w body ⟨15, k, v, low⟩ ⟨19, k, out, low⟩ (keyEvents n) := by
  by_cases h : n.keyCap = 0
  · apply ends 2
    simp [run, tick, body, ptr, fields.keyCap, keyEvents, h]
  · apply ends 5
    have read : load w.mem n.ptr 8 = some n.key := fields.key h
    simp [run, tick, body, ptr, fields.keyCap, keyEvents, h, base, read]

theorem value (w : World) (k : Saved) (v : Volatile) (low : Nat) (n : Node) (next : Nat)
    (fields : Fields w.mem n next) (base : k.r19 = n.ptr) (valid : n.Valid) :
    ∃ out, Reaches w body ⟨19, k, v, low⟩ ⟨25, k, out, low⟩ (valueEvents n) := by
  have tag : n.tag % 4294967296 = n.tag :=
    Nat.mod_eq_of_lt (Nat.lt_trans valid.tagFits (by decide))
  by_cases h : n.tag = 0
  · apply ends 2
    simp [run, tick, body, base, fields.tag, valueEvents, h]
  · by_cases empty : n.valueCap = 0
    · apply ends 4
      simp [run, tick, body, base, fields.tag, valueEvents, h, tag, empty, fields.valueCap h]
    · apply ends 7
      simp [run, tick, body, base, fields.tag, valueEvents, h, tag, empty,
        fields.valueCap h, fields.value h empty]

-- After the old X19 and FP/LR are restored the saved argument in X0
-- is passed to free. Its normal return goes directly to the caller.
theorem release (w : World) (k : Saved) (v : Volatile) (low lr ptr : Nat)
    (room : 32 ≤ k.sp) (pc : Nat) (fromCall : pc = 6 ∨ pc = 29) :
    ∃ out, Reaches w body ⟨pc, enter k ptr lr, v, low⟩
      ⟨lr, k, out, low⟩ [.free ptr] := by
  rcases fromCall with rfl | rfl <;>
    apply ends 5 <;>
    simp [run, tick, body, enter, Nat.sub_add_cancel room]

theorem leaf (w : World) (k : Saved) (v : Volatile) (low lr : Nat)
    (n : Node) (fields : Fields w.mem n 0) (room : 32 ≤ k.sp) :
    ∃ out, Reaches w body ⟨25, enter k n.ptr lr, v, low⟩ ⟨lr, k, out, low⟩
      [.read n.ptr 56 8 0] := by
  apply ends 5
  simp [run, tick, body, fields.nextPtr, enter, Nat.sub_add_cancel room]

theorem descend (w : World) (k : Saved) (v : Volatile) (low lr : Nat)
    (n : Node) (next : Nat) (fields : Fields w.mem n next) (nonempty : next ≠ 0) :
    Reaches w body ⟨25, enter k n.ptr lr, v, low⟩
      ⟨11, enter k next lr, ⟨next, v.tmp, 29⟩, low⟩ [.read n.ptr 56 8 next] := by
  refine ⟨4, ?_⟩
  simp [run, tick, body, enter, fields.nextPtr, nonempty]

theorem boxStart (w : World) (k : Saved) (v : Volatile) (low : Nat)
    (room : 32 ≤ k.sp) (nonempty : v.arg ≠ 0) :
    Reaches w body ⟨0, k, v, low⟩
      ⟨11, enter k v.arg v.lr, { v with lr := 6 }, min low (k.sp - 32)⟩ [] := by
  refine ⟨6, ?_⟩
  simp [run, tick, body, enter, room, nonempty, guard]

theorem boxNull (w : World) (k : Saved) (v : Volatile) (low : Nat) (empty : v.arg = 0) :
    Reaches w body ⟨0, k, v, low⟩ ⟨v.lr, k, v, low⟩ [] := by
  refine ⟨2, ?_⟩
  simp [run, tick, body, empty]

private theorem peak (sp low n : Nat) :
    min (min low (sp - 32)) (sp - 32 - 32 * n) = min low (sp - 32 * (n + 1)) := by
  omega

-- A direct call consumes the buffers and the whole tail. Its caller owns
-- the root, which may be a stack local never allocated by the heap.
theorem nodeSteps (w : World) (n : Node) (ns : List Node)
    (valid : Valid (n :: ns)) (linked : Linked w.mem (n :: ns))
    (k : Saved) (tmp lr low : Nat) (room : 32 * (ns.length + 1) ≤ k.sp) :
    ∃ out, Reaches w body ⟨11, k, ⟨n.ptr, tmp, lr⟩, low⟩
      ⟨lr, k, out, min low (k.sp - 32 * (ns.length + 1))⟩ (nodeEvents n ns) := by
  induction ns generalizing n k tmp lr low with
  | nil =>
    have space : 32 ≤ k.sp := by simpa using room
    have fields : Fields w.mem n 0 := linked.1
    let v := Volatile.mk n.ptr tmp lr
    let saved := enter k n.ptr lr
    let lo := min low (k.sp - 32)
    have a := prologue w k v low space
    obtain ⟨v1, b⟩ := key w saved v lo n 0 fields rfl rfl
    obtain ⟨v2, c⟩ := value w saved v1 lo n 0 fields rfl (valid n (by simp))
    obtain ⟨out, d⟩ := leaf w k v2 lo lr n fields space
    refine ⟨out, ?_⟩
    simpa only [nodeEvents, events, localEvents, head, keyEvents, valueEvents,
      List.append_assoc, List.append_nil, List.nil_append, List.length_nil, Nat.zero_add, Nat.mul_one]
      using join a (join b (join c d))
  | cons m ms ih =>
    simp only [List.length_cons] at room
    have space : 32 ≤ k.sp := by omega
    have fields : Fields w.mem n m.ptr := linked.1
    let v := Volatile.mk n.ptr tmp lr
    let saved := enter k n.ptr lr
    let lo := min low (k.sp - 32)
    have a := prologue w k v low space
    obtain ⟨v1, b⟩ := key w saved v lo n m.ptr fields rfl rfl
    obtain ⟨v2, c⟩ := value w saved v1 lo n m.ptr fields rfl (valid n (by simp))
    have d := descend w k v2 lo lr n m.ptr fields (Nat.ne_of_gt (valid m (by simp)).positive)
    have tailOk : Valid (m :: ms) := fun x h => valid x (List.mem_cons_of_mem _ h)
    have smaller : 32 * (ms.length + 1) ≤ (enter k m.ptr lr).sp := by
      change _ ≤ k.sp - 32
      omega
    obtain ⟨v3, sub⟩ := ih m tailOk linked.2 (enter k m.ptr lr) v2.tmp 29 lo smaller
    obtain ⟨out, free⟩ := release w k v3 (min lo (k.sp - 32 - 32 * (ms.length + 1)))
      lr m.ptr space 29 (.inr rfl)
    refine ⟨out, ?_⟩
    have path := join a (join b (join c (join d (join sub free))))
    simp only [lo, peak] at path
    simpa only [nodeEvents, events, localEvents, head, keyEvents, valueEvents,
      List.append_assoc, List.nil_append, List.length_cons] using path

def boxBytes : List Node → Nat
  | [] => 0
  | _ :: ns => 32 * (ns.length + 1 + 1)

theorem boxSteps (w : World) (ns : List Node) (valid : Valid ns) (linked : Linked w.mem ns)
    (k : Saved) (tmp lr : Nat) (room : boxBytes ns ≤ k.sp) :
    ∃ out, Reaches w body ⟨0, k, ⟨head ns, tmp, lr⟩, k.sp⟩
      ⟨lr, k, out, k.sp - boxBytes ns⟩ (events ns) := by
  cases ns with
  | nil => exact ⟨_, boxNull w k ⟨0, tmp, lr⟩ k.sp rfl⟩
  | cons n ns =>
    simp only [boxBytes] at room
    have space : 32 ≤ k.sp := by omega
    have a := boxStart w k ⟨n.ptr, tmp, lr⟩ k.sp space (Nat.ne_of_gt (valid n (by simp)).positive)
    have smaller : 32 * (ns.length + 1) ≤ (enter k n.ptr lr).sp := by
      change _ ≤ k.sp - 32
      omega
    obtain ⟨v, sub⟩ := nodeSteps w n ns valid linked (enter k n.ptr lr) tmp 6
      (min k.sp (k.sp - 32)) smaller
    obtain ⟨out, done⟩ := release w k v
      (min (min k.sp (k.sp - 32)) (k.sp - 32 - 32 * (ns.length + 1))) lr n.ptr space 6 (.inl rfl)
    refine ⟨out, ?_⟩
    have path := join a (join sub done)
    rw [peak] at path
    simpa only [Nat.min_eq_right (Nat.sub_le _ _), boxBytes, nodeEvents,
      head, events, List.nil_append] using path

run_cmd do
  checkNativeProofAxioms ``prologue
  checkNativeProofAxioms ``key
  checkNativeProofAxioms ``value
  checkNativeProofAxioms ``release
  checkNativeProofAxioms ``leaf
  checkNativeProofAxioms ``descend
  checkNativeProofAxioms ``boxStart
  checkNativeProofAxioms ``boxNull
  checkNativeProofAxioms ``nodeSteps
  checkNativeProofAxioms ``boxSteps

end NativeProof.DropExecution
