import LocalCGrantEvent

/-!
On the System path, the size check is followed by calloc(1,48).
The first live read and the postfix increment use the same index,
because reserve changes only the new bucket. Use this index for
the returned Block pointer without adding another registry load.
-/
namespace NativeProof.LocalCGrant
open LocalCFrame (Memory Visible inside)
open LocalCEvaluation (Policy Inserts)
open LocalCPrepare (Counts Static Run Mapped Same block event image size fresh enroll
  bumped bumpInserts enrollInserts putRun mapped captureInserts reserve reserveRun
  reserveInserts Untouched)
open LocalCCalloc (Grant)
open LocalCImages (Code)
open LocalCHash (load)
open LocalCLookupIO (seq)
open LocalCTest (word)
open LocalCInput (putInserts)
open LocalCMove (Writable)

structure Enrolled (v : Visible) (m u : Memory) (i : Nat) : Prop where
  counts : Counts v u (i+1)
  registered : Block v u i
  recorded : Recorded u i
  map : Mapped m u
  frame : ∀ j, Untouched i j → u j = m j

variable {m u t : Memory} {v : Visible} {i : Nat} {k : Nat → Code}

theorem enrolled (p : Policy) (counts : Counts v m i) (idx : i ≤ 2) :
    ∃ u, Run v p (enroll v 8208 48) m u ∧ Enrolled v m u i := by
  obtain ⟨b,live,step⟩ := bumped p counts.live (by omega) true
  have serial := (live.keep (b := 872) (n := 8) (by decide)).wordAt counts.serial
  obtain ⟨c,id,next⟩ := bumped p serial (by omega) false
  have stat := counts.s.after (live.map.trans id.map)
  let bytes := image 8208 48 (i+1)
  have width : bytes.length = 36 := size ..
  have lo : 896 ≤ block i := by unfold block; omega
  have hi : block i + 40 ≤ 4096 := by unfold block; omega
  obtain ⟨d,save,w⟩ := putRun p stat (block i) bytes (by omega)
  have reg := registered stat idx w
  have keep (a : Nat) (h : a+8 ≤ 896) : Same c d a 8 := w.same (by omega)
  have old : word v d 888 8 = some i :=
    (keep 888 (by decide)).wordAt ((id.keep (by decide)).wordAt ((live.keep (by decide)).wordAt counts.tick))
  obtain ⟨out,record,result⟩ := captured p (stat.after (mapped w)) idx old reg
  have all := live.map.trans (id.map.trans ((mapped w).trans result.map))
  have endEvent : 4400 ≤ event i := by unfold event; omega
  have kept (a : Nat) (h : a+8 ≤ 888) : Same c out a 8 :=
    (keep a (by omega)).trans (result.keep (by omega) (by omega))
  refine ⟨out,?_,⟨counts.s.after all,?_,(kept 872 (by decide)).wordAt id.got,result.tick⟩,
    reg.keep (result.keep (by omega) (by omega)),result.record,all,?_⟩
  · unfold enroll
    apply step
    · exact fun _ => bumpInserts fun _ => LocalCHash.joinInserts (putInserts ..) (captureInserts ..)
    apply next
    · exact fun _ => LocalCHash.joinInserts (putInserts ..) (captureInserts ..)
    exact save.thenDo record
  · exact (kept 864 (by decide)).wordAt ((id.keep (by decide)).wordAt live.got)
  · rintro j ⟨addr,tick,blk,ev⟩
    rw [result.frame _ tick (by omega) (by omega),w.frame _ (by simp only [inside]; omega),
      id.frame _ (by simp only [inside]; omega),live.frame _ (by simp only [inside]; omega)]

def create (v : Visible) := seq (reserve v 8208 48) (enroll v 8208 48)

def withFresh (v : Visible) (k : Nat → Code) :=
  load v 864 8 fun live =>
    if live < 80 then seq (create v) (k (block live)) else .stop

theorem createInserts (v : Visible) : Inserts v (create v) (create v) :=
  LocalCHash.joinInserts (reserveInserts ..) (enrollInserts ..)

theorem withFreshInserts (cont : ∀ a, Inserts v (k a) (k a)) :
    Inserts v (withFresh v k) (withFresh v k) := by
  unfold withFresh
  apply LocalCHash.loadInserts
  intro live
  split
  · exact LocalCHash.joinInserts (createInserts v) (cont _)
  · exact .stop

structure Created (v : Visible) (m u : Memory) (i : Nat) : Prop where
  counts : Counts v u (i+1)
  registered : Block v u i
  recorded : Recorded u i
  space : Writable u 8208 48
  zero : ∀ j, j < 48 → u (8208+j) = .byte 0
  map : Mapped m u
  frame : ∀ j, Untouched i j → (j < 8208 ∨ 8256 ≤ j) → u j = m j

theorem created (p : Policy) (counts : Counts v m i) (idx : i ≤ 2)
    (grant : Grant v m 8208 48) :
    ∃ u, Run v p (create v) m u ∧ Created v m u i := by
  let t := LocalCCalloc.granted m 8208 48
  obtain ⟨alloc,space,map⟩ := reserveRun p grant
  have prev (a : Nat) (h : a+8 ≤ 8192) : Same m t a 8 :=
    fun j hj => (LocalCCalloc.calloc grant).2.2.2 _ (by omega)
  have mid : Counts v t i := ⟨counts.s.after map, (prev 864 (by decide)).wordAt counts.live,
    (prev 872 (by decide)).wordAt counts.serial,(prev 888 (by decide)).wordAt counts.tick⟩
  obtain ⟨u,setup,done⟩ := enrolled p mid idx
  refine ⟨u,alloc.thenDo setup,done.counts,done.registered,done.recorded,
    done.map.onRange space,?_,map.trans done.map,?_⟩
  · intro j hj
    rw [done.frame _ (by unfold Untouched block event;omega)]
    exact (LocalCCalloc.calloc grant).2.2.1 j hj
  · intro j ok away
    rw [done.frame j ok]
    exact (LocalCCalloc.calloc grant).2.2.2 _ away

theorem freshRun (p : Policy) (counts : Counts v m i) (idx : i ≤ 2)
    (grant : Grant v m 8208 48) :
    ∃ u, Run v p (fresh v 8208 48) m u ∧ Created v m u i ∧
      ∀ {k : Nat → Code} {t}, (∀ a, Inserts v (k a) (k a)) → Run v p (k (block i)) u t →
        Run v p (withFresh v k) m t := by
  obtain ⟨u,ran,done⟩ := created p counts idx grant
  have bound : i < 80 := by omega
  refine ⟨u,?_,done,?_⟩
  · change Run v p (load v 864 8 (fun l => if l < 80 then create v else .stop)) m u
    apply Run.read counts.live
    · intro l
      split
      · exact createInserts v
      · exact .stop
    rw [if_pos bound]
    exact ran
  · intro k t add next
    unfold withFresh
    apply Run.read counts.live
    · intro l
      split
      · exact LocalCHash.joinInserts (createInserts v) (add _)
      · exact .stop
    rw [if_pos bound]
    exact ran.thenDo next

run_cmd do
  checkNativeProofAxioms ``enrolled
  checkNativeProofAxioms ``createInserts
  checkNativeProofAxioms ``withFreshInserts
  checkNativeProofAxioms ``created
  checkNativeProofAxioms ``freshRun

end NativeProof.LocalCGrant
