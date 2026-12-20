import LocalCRegrantCapture

/-!
The postfix live increment chooses which Block to overwrite. The
prefix serial increment gives its ID. The full 36-byte named image
survives capture_event, including the zero original array and claimed
flag. The four tail padding bytes remain outside the stores.
-/
namespace NativeProof.LocalCRegrant
open LocalCFrame (Visible Memory Cell inside window)
open LocalCEvaluation (Policy)
open LocalCPrepare (Run Mapped Same block event image size enroll bumped bumpInserts
  captureInserts putRun mapped)
open LocalCTest (word)
open LocalCInput (Write putInserts)
open LocalCHash (joinInserts)

def Unchanged (i j : Nat) :=
  (j < 864 ∨ 880 ≤ j) ∧ (j < 888 ∨ 896 ≤ j) ∧
  (j < block i ∨ block i+36 ≤ j) ∧ j ≠ event i ∧
  (j < event i+8 ∨ event i+32 ≤ j)

structure Enrolled (v : Visible) (m u : Memory) (i s ptr n : Nat) : Prop where
  counts : Counts v u (i+1) (s+1)
  registered : Registered v u i s ptr n
  header : window u ⟨block i,36⟩ = (image ptr n (s+1)).map Cell.byte
  entry : Captured u i s ptr n
  map : Mapped m u
  frame : ∀ j, Unchanged i j → u j = m j

variable {m : Memory} {v : Visible} {i s ptr n : Nat}

theorem enrollRun (p : Policy) (counts : Counts v m i s) (idx : i < 2)
    (limit : s < 4) (addr : ptr+n ≤ 8208) :
    ∃ u, Run v p (enroll v ptr n) m u ∧ Enrolled v m u i s ptr n := by
  obtain ⟨b,live,step⟩ := bumped p counts.live (by omega) true
  have serial := (live.keep (b := 872) (n := 8) (by decide)).wordAt counts.serial
  obtain ⟨c,id,next⟩ := bumped p serial (by omega) false
  have stat := counts.stat.after (live.map.trans id.map)
  let bytes := image ptr n (s+1)
  have width : bytes.length = 36 := size ..
  have lo : 896 ≤ block i := by unfold block; omega
  have hi : block i + 36 ≤ 4096 := by unfold block; omega
  obtain ⟨d,save,w⟩ := putRun p stat (block i) bytes (by omega)
  have reg := registered stat idx limit addr w
  have keep (a : Nat) (h : a+8 ≤ 896) : Same c d a 8 := w.same (by omega)
  have old : word v d 888 8 = some i :=
    (keep 888 (by decide)).wordAt ((id.keep (by decide)).wordAt ((live.keep (by decide)).wordAt counts.tick))
  obtain ⟨out,record,result⟩ := captureRun p (stat.after (mapped w)) idx old reg
  have all := live.map.trans (id.map.trans ((mapped w).trans result.map))
  have endEvent : 4400 ≤ event i := by unfold event; omega
  have kept (a : Nat) (h : a+8 ≤ 888) : Same c out a 8 :=
    (keep a (by omega)).trans (result.keep (by omega) (by omega))
  have final : Write out out (block i) bytes :=
    ⟨w.preserved (result.keep (by omega) (by omega)),fun _ _ => rfl⟩
  have header := final.image
  rw [width] at header
  refine ⟨out,?_,⟨counts.stat.after all,?_,(kept 872 (by decide)).wordAt id.got,result.tick⟩,
    registered (counts.stat.after all) idx limit addr final,header,result.entry,all,?_⟩
  · unfold enroll
    apply step
    · exact fun _ => bumpInserts fun _ => joinInserts (putInserts ..) (captureInserts ..)
    apply next
    · exact fun _ => joinInserts (putInserts ..) (captureInserts ..)
    exact save.thenDo record
  · exact (kept 864 (by decide)).wordAt ((id.keep (by decide)).wordAt live.got)
  · rintro j ⟨counters,tick,blk,op,words⟩
    rw [result.frame _ tick op words,w.frame _ (by simp only [inside]; omega),
      id.frame _ (by simp only [inside]; omega),live.frame _ (by simp only [inside]; omega)]

run_cmd checkNativeProofAxioms ``enrollRun

end NativeProof.LocalCRegrant
