import FrameHeapCounts
import FrameRawEventWords

/-! Compute snapshots and writes with actual shared addresses. The
    allocator only needs to avoid live references. A unique Arc is
    modified in place. Other holders retain the previous allocation. -/

namespace NativeProof.Frames.Vector
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
open Storage.Memory Storage.Memory.Events
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Allocator where
  pick : Roots → File → Nat
  unused : ∀ r s, owners r s (pick r s) = 0

def addresses (r : Roots) (s : File) : List Nat :=
  0 :: (r.saved ++ (waiting r ++ activeAddresses s).filterMap id)

def nextAddress (r : Roots) (s : File) : Nat :=
  (addresses r s).max (by simp [addresses]) + 1

def available : Allocator where
  pick := nextAddress
  unused := by
    intro r s
    have free : nextAddress r s ∉ addresses r s :=
      fun used => Nat.not_succ_le_self _ (List.le_max_of_mem used)
    simp [addresses,List.mem_filterMap] at free
    simp [owners,List.count_eq_zero,free]

theorem vacant (a : Allocator) (r : Roots) (s : File) (i : Nat) : Free r s i (a.pick r s) := by
  obtain ⟨waiting,localFree⟩ := Storage.Memory.empty.mp (a.unused r s)
  exact ⟨waiting,fun j _ => localFree j⟩

def snapshot (a : Allocator) (r : Roots) (h : Heap) (s : File) : Slot → Option (Heap × Slot)
  | .val (.words xs) =>
    let i := a.pick r s
    some (h.put i (.words xs),.shared i)
  | .uninit | .ghost | .unknown => none
  | x => some (h,x)

def modify (a : Allocator) (r : Roots) (h : Heap) (s : File) (v : Value) :
    Slot → Option (Heap × Slot)
  | .val _ | .borrowed _ => some (h,.val v)
  | .shared i =>
    let j := if owners r s i = 1 then i else a.pick r s
    some (h.put j v,.shared j)
  | _ => none

variable {a : Allocator} {r : Roots} {h h' : Heap} {s t : File} {i : Nat}
    {x y : Slot} {v : Value} {o : TOp}

theorem copied (ok : snapshot a r h s x = some (h',y)) : Loan r s i h x h' y := by
  cases x with
  | val val =>
    cases val <;> cases Option.some.inj ok
    · exact .flag _
    · exact .number _ _
    · exact .promote _ (vacant _ _ _ _)
  | shared => cases Option.some.inj ok; exact .shared _
  | borrowed => cases Option.some.inj ok; exact .borrowed _
  | _ => cases ok

theorem modified (hit : s[i]? = some x) (ok : modify a r h s v x = some (h',y)) :
    Modify r s i h v x h' y := by
  cases x with
  | val => cases Option.some.inj ok; exact .owned _
  | borrowed => cases Option.some.inj ok; exact .clone _
  | shared j =>
    by_cases one : owners r s j = 1
    · simp only [modify,if_pos one] at ok
      cases Option.some.inj ok
      exact .arc _ ((sole hit).mpr one)
    simp only [modify,if_neg one] at ok
    cases Option.some.inj ok
    exact .arc _ (vacant _ _ _ _)
  | _ => cases ok

def operand (a : Allocator) (r : Roots) (h : Heap) (s : File) : TOp → Option (Heap × File × Slot)
  | .copy i => do
    let x ← s[i]?
    let (h',y) ← snapshot a r h s x
    return (h',s.setIfInBounds i y,y)
  | .number tag n => some (h,s,.val (.number tag n))
  | .bool b => some (h,s,.val (.flag b))

theorem readSlot (ok : operand a r h s o = some (h',t,y)) :
    Operand r h s o h' t y := by
  cases o with
  | copy =>
    simp only [operand,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,hit,⟨_,_⟩,made,eq⟩ := ok
    cases eq
    exact .copy hit (copied made)
  | number => cases Option.some.inj ok; exact .number _ _
  | bool => cases Option.some.inj ok; exact .flag _

run_cmd do
  checkNativeProofAxioms ``copied
  checkNativeProofAxioms ``modified
  checkNativeProofAxioms ``readSlot

end NativeProof.Frames.Vector
