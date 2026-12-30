import FrameVectorOriginEvents
import FrameVectorTrace

/-! In the contract-disabled fragment every successful call uses
    ordinary stack dispatch. In particular, even before inspecting
    the callee, the borrowed first-slot test for fold descent is false.
    No production storage object is assumed to have a fixed address. -/

namespace NativeProof.Frames.Storage.Memory.Origin
open CoreExec RuntimeFrame RuntimeTrace TypeErasure Events
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def FoldGuard (s : File) : Prop := ∃ i, s[0]? = some (.borrowed i)

def Admissible : World → Prop
  | ⟨_,.returned _ _ _⟩ => True
  | ⟨_,.active _ frames⟩ => ∀ f ∈ frames, ¬ FoldGuard f.slots

variable {x y : World} {p : Program} {n : Nat} {eval : Evaluator}
    {h : Heap} {s : File} {f : TypedFn} {args : List Value}

theorem classification (ok : FileOK h s) {i : Nat} {x : Slot} (read : s[i]? = some x) :
    x = .uninit ∨ (∃ v, x = .val v) ∨
      ∃ addr xs, x = .shared addr ∧ h.shared addr = .words xs := by
  have payload := ok.fetch read
  cases x with
  | uninit => exact .inl rfl
  | val => exact .inr (.inl ⟨_,rfl⟩)
  | shared =>
    obtain ⟨xs,words⟩ := payload
    exact .inr (.inr ⟨_,xs,rfl,words⟩)
  | _ => contradiction

theorem absent (ok : Ready x) : Admissible x := by
  rcases x with ⟨_,st⟩
  cases st with
  | returned => exact True.intro
  | active =>
    rintro frame mem ⟨_,borrowed⟩
    exact (ok frame mem).fetch borrowed

theorem ordinary (ran : Path eval p n (initial h f args) y) : Admissible y :=
  absent (reached ran)

open Vector.Trace

theorem frames {rows : Rows} (start : Ready x) (log : Emits p x rows y) :
    ∀ row ∈ rows, ∃ ticks heap frames,
      row = Vector.Trace.snapshot ticks heap frames ∧ StackOK heap frames ∧
      ∀ f ∈ frames, ¬ FoldGuard f.slots := by
  induction log with
  | stop => simp
  | step edge _ ih =>
    intro row mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,_,_,rfl,start,absent start⟩
    exact ih (step start edge) row tail

theorem observed {a : Vector.Allocator} {rows : Rows} {ticks : Nat} {answer : Bool}
    (hit : collect a p n (initial h f args) [] = some (rows,ticks,answer)) :
    ∀ row ∈ rows, ∃ ticks heap frames,
      row = Vector.Trace.snapshot ticks heap frames ∧ StackOK heap frames ∧
      ∀ f ∈ frames, ¬ FoldGuard f.slots := by
  obtain ⟨_,_,_,_,log⟩ := matched hit
  exact frames (entry _ _ _) log

run_cmd do
  checkNativeProofAxioms ``classification
  checkNativeProofAxioms ``ordinary
  checkNativeProofAxioms ``observed

end NativeProof.Frames.Storage.Memory.Origin
