import FrameVectorOriginSlots

/-! Transfer the origin invariant through calls in both directions.
    A moved slot becomes uninitialized in its source. The same slot
    can later return through a pending writeback. -/

namespace NativeProof.Frames.Storage.Memory.Origin
open CoreExec RuntimeFrame RuntimeTrace TypeErasure Events
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def SlotsOK (h : Heap) (xs : List Slot) : Prop := ∀ x ∈ xs, Internal h x

def StackOK (h : Heap) (frames : List Frame) : Prop := ∀ f ∈ frames, FileOK h f.slots

variable {h h' : Heap} {s t u : File} {x : Slot} {r : Roots} {a : TArg}
    {i n : Nat} {xs : List Slot} {args : List TArg}
    {writes : Cursor.Roots} {rest : List Frame} {fr : Frame}

theorem acquired (source : FileOK h s) (got : Acquire r h s a h' t x) :
    Preserves h h' ∧ FileOK h' t ∧ Internal h' x := by
  cases got with
  | value used | shared used => exact operand source used
  | mutable hit _ =>
    exact ⟨unchanged,source.store (x := .uninit) True.intro _,source.fetch hit⟩

theorem bound (source : FileOK h s) (made : Bind r h s i args h' t xs writes) :
    Preserves h h' ∧ FileOK h' t ∧ SlotsOK h' xs := by
  induction made with
  | nil => exact ⟨unchanged,source,by simp [SlotsOK]⟩
  | cons first _ ih =>
    obtain ⟨kept,safe,slot⟩ := acquired source first
    obtain ⟨others,after,more⟩ := ih safe
    refine ⟨kept.trans others,after,?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact slot.later others
    exact more _ old

theorem entered (f : TypedFn) (pending : Option Cursor.Pending) (safe : SlotsOK h xs) :
    FileOK h (enter f xs pending).slots := by
  intro x mem
  rcases List.mem_append.mp (List.mem_toArray.mp mem) with old | added
  · exact safe x old
  cases (List.mem_replicate.mp added).2
  exact True.intro

theorem truncated (source : FileOK h s) (n : Nat) : FileOK h (truncate s n) := by
  intro x mem
  have used := List.mem_of_mem_take (List.mem_toArray.mp mem)
  exact source _ (by simpa using used)

theorem restored (child : FileOK h s) (caller : FileOK h t)
    (ok : restore h s t writes = some u) : FileOK h u := by
  induction writes generalizing s t with
  | nil => cases Option.some.inj ok; exact caller
  | cons item tail ih =>
    rcases item with ⟨param,dst⟩
    simp only [restore,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,hit,_,_,_,_,later⟩ := ok
    exact ih (child.store (x := .uninit) True.intro _) (caller.store (child.fetch hit) _) later

theorem StackOK.later (source : StackOK h rest) (ok : Preserves h h') :
    StackOK h' rest := fun f mem => (source f mem).later ok

theorem appended : StackOK h (rest ++ [fr]) ↔ StackOK h rest ∧ FileOK h fr.slots := by
  simp [StackOK,List.mem_append,or_imp,forall_and]

run_cmd do
  checkNativeProofAxioms ``bound
  checkNativeProofAxioms ``entered
  checkNativeProofAxioms ``restored
  checkNativeProofAxioms ``appended

end NativeProof.Frames.Storage.Memory.Origin
