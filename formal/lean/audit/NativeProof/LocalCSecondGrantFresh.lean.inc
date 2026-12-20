import LocalCSecondGrantCapture
import LocalCRegrantEnroll
import LocalCGrantFresh

/-!
A 48-byte allocation starts past the input area. Keep the carried
serial independent of the slot number. The explicit grant exposes
and frees the extra range even when the input area is fully occupied.
-/
namespace NativeProof.LocalCSecondGrant
open LocalCFrame (Visible Memory inside)
open LocalCEvaluation (Policy Inserts)
open LocalCPrepare (Run Mapped Same block event image size enroll bumped bumpInserts
  captureInserts putRun mapped Untouched reserveRun)
open LocalCRegrant (Counts Enrolled Allocated Unchanged)
open LocalCGrant (create createInserts withFresh)
open LocalCImages (Code)
open LocalCTest (word)
open LocalCInput (Write putInserts)
open LocalCHash (joinInserts)

variable {m : Memory} {v : Visible} {i s : Nat}

theorem enrollRun (p : Policy) (counts : Counts v m i s) (idx : i ≤ 2)
    (limit : s ≤ 4) :
    ∃ u, Run v p (enroll v 8208 48) m u ∧ Enrolled v m u i s 8208 48 := by
  obtain ⟨b,live,step⟩ := bumped p counts.live (by omega) true
  have serial := (live.keep (b := 872) (n := 8) (by decide)).wordAt counts.serial
  obtain ⟨c,id,next⟩ := bumped p serial (by omega) false
  have stat := counts.stat.after (live.map.trans id.map)
  let bytes := image 8208 48 (s+1)
  have width : bytes.length = 36 := size ..
  have lo : 896 ≤ block i := by unfold block; omega
  have hi : block i + 36 ≤ 4096 := by unfold block; omega
  obtain ⟨d,save,w⟩ := putRun p stat (block i) bytes (by omega)
  have reg := registered stat idx limit w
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
    registered (counts.stat.after all) idx limit final,header,result.entry,all,?_⟩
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

theorem freshRun (p : Policy) (counts : Counts v m i s) (idx : i ≤ 2)
    (limit : s ≤ 4) (grant : LocalCCalloc.Grant v m 8208 48) :
    ∃ u, Allocated v m u i s 8208 48 ∧ Mapped m u ∧
      (∀ j, j < 48 → u (8208+j) = .byte 0) ∧
      ∀ {k : Nat → Code} {t}, (∀ a, Inserts v (k a) (k a)) → Run v p (k (block i)) u t →
        Run v p (withFresh v k) m t := by
  let t := LocalCCalloc.granted m 8208 48
  obtain ⟨alloc,space,map⟩ := reserveRun p grant
  obtain ⟨_,_,cleared,unchanged⟩ := LocalCCalloc.calloc grant
  have prev (a : Nat) (h : a+8 ≤ 8192) : Same m t a 8 :=
    fun j hj => unchanged _ (by omega)
  have after : Counts v t i s := ⟨counts.stat.after map,(prev 864 (by decide)).wordAt counts.live,
    (prev 872 (by decide)).wordAt counts.serial,(prev 888 (by decide)).wordAt counts.tick⟩
  obtain ⟨u,run,done⟩ := enrollRun p after idx limit
  refine ⟨u,⟨done.counts,done.registered,done.header,done.entry,done.map.onRange space,?_⟩,
    map.trans done.map,?_,?_⟩
  · rintro j ⟨⟨counters,tick,blk,ev⟩,away⟩
    exact (done.frame j ⟨counters,tick,by omega,by omega,by omega⟩).trans (unchanged j away)
  · intro j hj
    rw [done.frame _ (by unfold Unchanged block event; omega)]
    exact cleared j hj
  · intro k u' add next
    unfold withFresh
    apply Run.read counts.live
    · intro live
      split
      · exact joinInserts (createInserts v) (add _)
      · exact .stop
    rw [if_pos (by omega : i < 80)]
    exact (alloc.thenDo run).thenDo next

run_cmd do
  checkNativeProofAxioms ``enrollRun
  checkNativeProofAxioms ``freshRun

end NativeProof.LocalCSecondGrant
