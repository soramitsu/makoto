import FrameVectorReadEvents

/-! First-appearance numbers identify exactly the same allocation,
    even when equal arrays occupy distinct addresses. Renumbering
    shared allocations injectively leaves every pre-pass row intact. -/

namespace NativeProof.Frames.Vector.Readback
open RuntimeFrame RuntimeEntry RuntimeTrace TypeErasure
open Storage.Memory Storage.Memory.Events
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {rename : Nat → Nat} {xs : List Nat} {a b : Nat} {frames : List Frame}

theorem index (used : a ∈ xs) : xs[xs.idxOf a]? = some a := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases same : x = a
    · subst x
      simp
    have other : (x == a) = false := beq_eq_false_iff_ne.mpr same
    simp [List.idxOf_cons,other,ih ((List.mem_cons.mp used).resolve_left (Ne.symm same))]

theorem alias (left : a ∈ xs) (right : b ∈ xs) :
    xs.eraseDups.idxOf a = xs.eraseDups.idxOf b ↔ a = b := by
  constructor
  · intro same
    have first := index (List.mem_eraseDups.mpr left)
    rw [same] at first
    exact Option.some.inj (first.symm.trans (index (List.mem_eraseDups.mpr right)))
  · rintro rfl
    rfl

theorem reachable {f : Frame} {i : Nat} (mem : f ∈ frames)
    (hit : f.slots[i]? = some (.shared a)) : a ∈ addresses frames := by
  apply List.mem_flatMap.mpr
  exact ⟨f,mem,List.mem_filterMap.mpr ⟨_,
    by simpa using Array.mem_of_getElem? hit,rfl⟩⟩

theorem sameNumber {f g : Frame} {i j : Nat}
    (mf : f ∈ frames) (mg : g ∈ frames)
    (left : f.slots[i]? = some (.shared a)) (right : g.slots[j]? = some (.shared b)) :
    (addresses frames).eraseDups.idxOf a = (addresses frames).eraseDups.idxOf b ↔ a = b :=
  alias (reachable mf left) (reachable mg right)

private theorem test (one : Function.Injective rename) (x y : Nat) :
    (rename x == rename y) = (x == y) := by
  by_cases eq : x = y
  · simp [eq]
  have no : rename x ≠ rename y := fun bad => eq (one bad)
  rw [beq_eq_false_iff_ne.mpr no,beq_eq_false_iff_ne.mpr eq]

private theorem dedup (one : Function.Injective rename) (xs : List Nat) :
    (xs.map rename).eraseDups = xs.eraseDups.map rename := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [List.map_cons,List.eraseDups_cons,List.eraseDups_cons,List.map_cons,List.filter_map]
    simp only [Function.comp_def,test one]
    rw [dedup one]
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem stable (one : Function.Injective rename) (xs : List Nat) (a : Nat) :
    (xs.map rename).eraseDups.idxOf (rename a) = xs.eraseDups.idxOf a ∧
    (xs.map rename).count (rename a) = xs.count a := by
  rw [dedup one]
  have indexes : ∀ ys : List Nat, (ys.map rename).idxOf (rename a) = ys.idxOf a := by
    intro ys
    induction ys with
    | nil => rfl
    | cons x xs ih => simp [List.idxOf_cons,test one,ih]
  refine ⟨indexes _,?_⟩
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.count_cons,test one,ih]

def freshSlot (rename : Nat → Nat) : Slot → Slot
  | .shared i => .shared (rename i)
  | x => x

def freshFrame (rename : Nat → Nat) (f : Frame) : Frame :=
  { f with slots := f.slots.map (freshSlot rename) }

theorem renamed (rename : Nat → Nat) (frames : List Frame) :
    addresses (frames.map (freshFrame rename)) = (addresses frames).map rename := by
  have slots : Slot.address ∘ freshSlot rename = fun x => x.address.map rename := by
    funext x
    cases x <;> rfl
  simp only [addresses,List.flatMap_map,freshFrame,Array.toList_map,List.filterMap_map,
    slots,List.map_flatMap,List.map_filterMap]

theorem invariant {h g : Heap} (one : Function.Injective rename)
    (shared : ∀ a, g.shared (rename a) = h.shared a) (borrowed : g.borrowed = h.borrowed)
    (ticks : Nat) (frames : List Frame) :
    Trace.snapshot ticks g (frames.map (freshFrame rename)) = Trace.snapshot ticks h frames := by
  let xs := addresses frames
  have slots : Trace.slot g (xs.map rename) ∘ freshSlot rename = Trace.slot h xs := by
    funext x
    cases x with
    | shared a =>
      obtain ⟨idx,count⟩ := stable one xs a
      simp [freshSlot,Trace.slot,idx,count,shared]
    | borrowed => simp [freshSlot,Trace.slot,borrowed]
    | _ => rfl
  change ticks :: _ :: (frames.map (freshFrame rename)).flatMap
    (Trace.frame g (addresses (frames.map (freshFrame rename)))) = _
  rw [renamed,List.length_map,List.flatMap_map]
  change ticks :: frames.length ::
    frames.flatMap (fun f => Trace.frame g (xs.map rename) (freshFrame rename f)) =
    ticks :: frames.length :: frames.flatMap (Trace.frame h xs)
  congr 2
  congr 1
  funext f
  simp only [Trace.frame,freshFrame,Array.size_map,Array.toList_map,List.flatMap_map]
  rw [show (fun x => Trace.slot g (xs.map rename) (freshSlot rename x)) = Trace.slot h xs from slots]

run_cmd do
  checkNativeProofAxioms ``alias
  checkNativeProofAxioms ``sameNumber
  checkNativeProofAxioms ``stable
  checkNativeProofAxioms ``invariant

end NativeProof.Frames.Vector.Readback
