import FrameRawEventWords

/-! The kernel starts with owned arguments only. In this fragment
    snapshot promotion and array writes cannot manufacture a borrowed
    reference, a ghost slot or a shared scalar. -/

namespace NativeProof.Frames.Storage.Memory.Origin
open CoreExec RuntimeFrame RuntimeTrace TypeErasure Events
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def WordArray (v : Value) : Prop := ∃ xs, v = .words xs

def Internal (h : Heap) : Slot → Prop
  | .uninit | .val _ => True
  | .shared i => WordArray (h.shared i)
  | _ => False

def FileOK (h : Heap) (s : File) : Prop := ∀ x ∈ s, Internal h x

def Preserves (h h' : Heap) : Prop :=
  ∀ i, WordArray (h.shared i) → WordArray (h'.shared i)

variable {r : Roots} {h h' h'' : Heap} {s t : File} {x y : Slot}
    {xs : List Nat} {i : Nat} {pl : Place} {o : TOp}

theorem unchanged : Preserves h h := fun _ ok => ok

theorem Preserves.trans (a : Preserves h h') (b : Preserves h' h'') :
    Preserves h h'' := fun i ok => b i (a i ok)

theorem written : Preserves h (h.put i (.words xs)) := by
  intro j ok
  simp only [Heap.put]
  split
  · exact ⟨_,rfl⟩
  exact ok

theorem Internal.later (source : Internal h x) (ok : Preserves h h') :
    Internal h' x := by
  cases x with
  | shared => exact ok _ source
  | _ => exact source

theorem FileOK.later (source : FileOK h s) (ok : Preserves h h') :
    FileOK h' s := fun x mem => (source x mem).later ok

theorem FileOK.store (source : FileOK h s) (ok : Internal h x) (i : Nat) :
    FileOK h (s.setIfInBounds i x) := by
  intro y mem
  obtain ⟨j,hit⟩ := Array.mem_iff_getElem?.mp mem
  rw [Array.getElem?_setIfInBounds] at hit
  split at hit
  · split at hit
    · cases hit; exact ok
    contradiction
  exact source y (Array.mem_of_getElem? hit)

theorem FileOK.fetch (source : FileOK h s) (ok : s[i]? = some x) :
    Internal h x := source x (Array.mem_of_getElem? ok)

theorem copied (ok : Internal h x) (loan : Loan r s i h x h' y) :
    Preserves h h' ∧ Internal h' y := by
  cases loan with
  | promote => exact ⟨written,by simp [Internal,WordArray,Heap.put]⟩
  | _ => exact ⟨unchanged,ok⟩

theorem updated (write : Modify r s i h (.words xs) x h' y) :
    Preserves h h' ∧ Internal h' y := by
  cases write with
  | arc => exact ⟨written,by simp [Internal,WordArray,Heap.put]⟩
  | _ => exact ⟨unchanged,True.intro⟩

theorem operand (source : FileOK h s) (used : Operand r h s o h' t y) :
    Preserves h h' ∧ FileOK h' t ∧ Internal h' y := by
  cases used with
  | copy hit loan =>
    obtain ⟨kept,payload⟩ := copied (source.fetch hit) loan
    exact ⟨kept,(source.later kept).store payload _,payload⟩
  | _ => exact ⟨unchanged,source,True.intro⟩

theorem assigned (source : FileOK h s) (made : Assign r h s pl o h' t) :
    Preserves h h' ∧ FileOK h' t := by
  cases made with
  | whole used _ =>
    obtain ⟨kept,src,payload⟩ := operand source used
    exact ⟨kept,src.store payload _⟩
  | indexed _ _ _ _ _ write =>
    obtain ⟨kept,payload⟩ := updated write
    exact ⟨kept,(source.later kept).store payload _⟩

run_cmd do
  checkNativeProofAxioms ``copied
  checkNativeProofAxioms ``updated
  checkNativeProofAxioms ``assigned

end NativeProof.Frames.Storage.Memory.Origin
