import LocalCRegrantSteps

/-!
The thirteen retained events of fresh on the System input path.
The list is fixed by the live count, the old serial, the chosen range
and its length. No prior buffer contents or positions enter it.
-/
namespace NativeProof.LocalCRegrant
open LocalCFrame (Visible Memory)
open LocalCEvaluation (Eval Policy Files Event)
open LocalCPrepare (block image Same fresh enroll reserveRun)
open LocalCTest (word)

def enrollEvents (i s ptr n : Nat) :=
  increment 864 i true :: increment 872 s false :: save (block i) (image ptr n (s+1)) ::
    captureEvents i s ptr n

def events (i s ptr n : Nat) :=
  getWord 864 i :: allocated ptr n :: cleared ptr n :: enrollEvents i s ptr n

variable {v : Visible} {p : Policy} {m u : Memory} {f g : Files}
  {es : List Event} {i s ptr n : Nat}

theorem enrollTrace (counts : Counts v m i s) (idx : i < 2) (limit : s < 4)
    (hi : ptr+n ≤ 8208) (run : Eval p (enroll v ptr n) m f () u g es) :
    es = enrollEvents i s ptr n ∧ g = f := by
  obtain ⟨b,_,rfl,live,next⟩ := bumpTail counts.live (by omega) run
  have serial := (live.keep (b := 872) (n := 8) (by decide)).wordAt counts.serial
  obtain ⟨c,_,rfl,id,store⟩ := bumpTail serial (by omega) next
  simp only [if_true,Bool.false_eq_true,if_false] at store
  obtain ⟨d,_,rfl,w,record⟩ := saveTail store
  have stat := counts.stat.after (live.map.trans id.map)
  have reg := registered stat idx limit hi w
  have before : Same c d 888 8 :=
    w.same (by left; unfold block; omega)
  have tick := before.wordAt ((id.keep (by decide)).wordAt ((live.keep (by decide)).wordAt counts.tick))
  obtain ⟨rfl,rfl⟩ := captureTrace idx tick reg record
  exact ⟨rfl,rfl⟩

theorem freshTrace (counts : Counts v m i s) (idx : i < 2) (limit : s < 4)
    (lo : 8192 ≤ ptr) (hi : ptr+n ≤ 8208) (ran : Eval p (fresh v ptr n) m f () u g es) :
    es = events i s ptr n ∧ g = f := by
  unfold fresh at ran
  split at ran
  · cases ran
  · rename_i active
    obtain ⟨_,rfl,rest⟩ := readTail counts.live ran
    simp only [if_pos (by omega : i < 80),if_neg (by omega : ptr ≠ 0)] at rest
    obtain ⟨_,rfl,free,run⟩ := reserveTail rest
    have grant : LocalCCalloc.Grant v m ptr n :=
      ⟨by omega,active,by omega,counts.stat.pub hi,free⟩
    obtain ⟨_,_,map⟩ := reserveRun p grant
    have kept {a : Nat} (h : a+8 ≤ 8192) : Same m (LocalCCalloc.granted m ptr n) a 8 :=
      fun _ _ => (LocalCCalloc.calloc grant).2.2.2 _ (by omega)
    have after : Counts v (LocalCCalloc.granted m ptr n) i s :=
      ⟨counts.stat.after map,(kept (by decide)).wordAt counts.live,
        (kept (by decide)).wordAt counts.serial,(kept (by decide)).wordAt counts.tick⟩
    obtain ⟨rfl,rfl⟩ := enrollTrace after idx limit hi run
    exact ⟨rfl,rfl⟩

theorem eventCount (i s ptr n : Nat) : (events i s ptr n).length = 13 := rfl

theorem freshExact (p : Policy) (counts : Counts v m i s) (idx : i < 2) (limit : s < 4)
    (nonempty : 0 < n) (size : n ≤ 8) (lo : 8192 ≤ ptr) (hi : ptr+n ≤ 8208)
    (free : ∀ j, j < n → m (ptr+j) = .freed) :
    ∃ u, Allocated v m u i s ptr n ∧ (∀ j, j < n → u (ptr+j) = .byte 0) ∧
      ∀ f, Eval p (fresh v ptr n) m f () u f (events i s ptr n) := by
  obtain ⟨u,run,alloc,zero,_⟩ := freshZero p counts idx limit nonempty size lo hi free
  obtain ⟨_,exec⟩ := run.exec
  refine ⟨u,alloc,zero,?_⟩
  intro f
  rw [← (freshTrace counts idx limit lo hi (exec f)).1]
  exact exec f

run_cmd do
  checkNativeProofAxioms ``enrollTrace
  checkNativeProofAxioms ``freshTrace
  checkNativeProofAxioms ``eventCount
  checkNativeProofAxioms ``freshExact

end NativeProof.LocalCRegrant
