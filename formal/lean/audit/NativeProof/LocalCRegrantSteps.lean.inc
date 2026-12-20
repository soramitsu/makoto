import LocalCRegrantAccess

/-!
A completed allocation executed both calloc operations. In particular,
one occupied byte anywhere in the requested range prevents completion
even if the caller chooses an otherwise valid registry index.
-/
namespace NativeProof.LocalCRegrant
open LocalCFrame (Visible Memory install accesses)
open LocalCEvaluation (Eval Policy Files Event)
open LocalCImages (Code)
open LocalCPrepare (block event fields fresh reserve capture push)
open LocalCCalloc (granted)
open LocalCLookupIO (seq)
open LocalCTest (word)

def allocated (ptr n : Nat) :=
  Event.access (.allocate ptr n) (LocalCCalloc.reserve ptr n)

def cleared (ptr n : Nat) :=
  Event.access (LocalCCalloc.clear ptr n) (LocalCCalloc.zero ptr n)

def captureEvents (i s ptr n : Nat) :=
  [getWord 888 i,getWord (block i+16) (s+1),getWord (block i) ptr,getWord (block i+8) n,
    increment 888 i true,save (event i) [65],save (event i+8) (fields (s+1) ptr n)]

variable {v : Visible} {p : Policy} {m u : Memory} {f g : Files}
  {es : List Event} {i s ptr n j : Nat} {r : Code}

theorem reserveTail (run : Eval p (seq (reserve v ptr n) r) m f () u g es) :
    ∃ tail, es = allocated ptr n :: cleared ptr n :: tail ∧
      (∀ j, j < n → m (ptr+j) = .freed) ∧
      Eval p r (granted m ptr n) f () u g tail := by
  rw [reserve,thenAccess] at run
  obtain ⟨e,_,ok,rfl,rest⟩ := accessOnly run
  have first : e = LocalCCalloc.reserve ptr n := (accesses ok).2.1
  subst e
  simp only [thenAccess] at rest
  obtain ⟨w,_,clear,rfl,next⟩ := accessOnly rest
  have second : w = LocalCCalloc.zero ptr n := (accesses clear).2.1
  subst w
  refine ⟨_,rfl,?_,next⟩
  intro k hk
  have live := ((accesses ok).2.2.2 (ptr+k) (by
    simp [LocalCFrame.inside,LocalCFrame.target,hk])).1
  simpa [LocalCFrame.writable] using live

theorem overlap (offset : j < n) (occupied : m (ptr+j) ≠ .freed) :
    ¬ Eval p (fresh v ptr n) m f () u g es := by
  intro run
  unfold fresh at run
  split at run
  · cases run
  obtain ⟨e,_,_,_,rest⟩ := accessOnly run
  have same : install m (.load 864 8) e = m := by
    funext k
    simp [install,LocalCFrame.target,LocalCFrame.inside]
  by_cases idx : LocalCTest.little e.reads < 80
  · simp only [same,if_pos idx] at rest
    obtain ⟨_,_,free,_⟩ := reserveTail rest
    exact occupied (free j offset)
  · simp only [same,if_neg idx] at rest
    cases rest

theorem captureTrace (idx : i < 2) (tick : word v m 888 8 = some i)
    (reg : Registered v m i s ptr n)
    (run : Eval p (capture v (block i)) m f () u g es) :
    es = captureEvents i s ptr n ∧ g = f := by
  obtain ⟨_,rfl,body⟩ := readTail tick run
  simp only [if_pos (by omega : i < 80)] at body
  obtain ⟨_,rfl,addr⟩ := readTail reg.identity body
  obtain ⟨_,rfl,width⟩ := readTail reg.pointer addr
  obtain ⟨_,rfl,store⟩ := readTail reg.size width
  obtain ⟨_,_,rfl,_,tag⟩ := bumpTail tick (by omega) store
  obtain ⟨_,_,rfl,_,data⟩ := saveTail tag
  obtain ⟨rfl,rfl⟩ := saveLast data
  exact ⟨rfl,rfl⟩

run_cmd do
  checkNativeProofAxioms ``reserveTail
  checkNativeProofAxioms ``overlap
  checkNativeProofAxioms ``captureTrace

end NativeProof.LocalCRegrant
