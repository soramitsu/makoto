import LocalCPrepareCapture

/-!
fresh in the System harness, including the allocator, the postfix live
index, the new serial, named Block fields, and the allocation event.
The caller supplies an unused address, never block contents or IDs.
-/
namespace NativeProof.LocalCPrepare
open LocalCFrame (Memory Visible Byte inside Cell)
open LocalCEvaluation (Policy Inserts)
open LocalCImages (Code)
open LocalCHash (load)
open LocalCTest (word)
open LocalCInput (put putInserts)
open LocalCLookupIO (seq)

def enroll (v : Visible) (ptr n : Nat) : Code :=
  bump v 864 true fun j =>
    bump v 872 false fun id =>
      seq (put v (block j) (image ptr n id)) (capture v (block j))

def fresh (v : Visible) (ptr n : Nat) : Code :=
  if n = 0 then .stop else
  load v 864 8 fun live =>
    if live < 80 then seq (reserve v ptr n) (if ptr = 0 then .stop else enroll v ptr n)
    else .stop

theorem enrollInserts (v : Visible) (ptr n : Nat) :
    Inserts v (enroll v ptr n) (enroll v ptr n) :=
  bumpInserts fun _ => bumpInserts fun _ =>
    LocalCHash.joinInserts (putInserts ..) (captureInserts ..)

structure Counts (v : Visible) (m : Memory) (i : Nat) : Prop where
  s : Static v m
  live : word v m 864 8 = some i
  serial : word v m 872 8 = some i
  tick : word v m 888 8 = some i

-- The interval occupied by inside is between serial and event_count.
def Untouched (i j : Nat) :=
  (j < 864 ∨ 880 ≤ j) ∧ (j < 888 ∨ 896 ≤ j) ∧
  (j < block i ∨ block i+40 ≤ j) ∧ (j < event i ∨ event i+32 ≤ j)

def Far (i j : Nat) := Untouched i j ∧ (j < heap i ∨ heap i+8 ≤ j)

structure Enrollment (v : Visible) (m u : Memory) (i n : Nat) : Prop where
  counts : Counts v u (i+1)
  registered : Registered v u i n
  map : Mapped m u
  frame : ∀ j, Untouched i j → u j = m j

variable {m u t : Memory} {v : Visible} {i n : Nat}

theorem enrolled (p : Policy) (counts : Counts v m i) (idx : i < 2) (limit : n ≤ 8) :
    ∃ u, Run v p (enroll v (heap i) n) m u ∧ Enrollment v m u i n := by
  obtain ⟨b,live,step⟩ := bumped p counts.live (by omega) true
  have serial := (live.keep (b := 872) (n := 8) (by decide)).wordAt counts.serial
  obtain ⟨c,id,next⟩ := bumped p serial (by omega) false
  have stat := counts.s.after (live.map.trans id.map)
  let bytes := image (heap i) n (i+1)
  have width : bytes.length = 36 := size ..
  have lo : 896 ≤ block i := by unfold block; omega
  have hi : block i + 40 ≤ 4096 := by unfold block; omega
  obtain ⟨d,save,w⟩ := putRun p stat (block i) bytes (by omega)
  have reg := registered stat idx limit w
  have keep (a : Nat) (h : a+8 ≤ 896) : Same c d a 8 := w.same (by omega)
  have old : word v d 888 8 = some i :=
    (keep 888 (by decide)).wordAt ((id.keep (by decide)).wordAt ((live.keep (by decide)).wordAt counts.tick))
  obtain ⟨out,record,result⟩ := captured p (stat.after (mapped w)) idx old reg
  have all := live.map.trans (id.map.trans ((mapped w).trans result.map))
  have endEvent : 4400 ≤ event i := by unfold event; omega
  have kept (a : Nat) (h : a+8 ≤ 888) : Same c out a 8 :=
    (keep a (by omega)).trans (result.keep (by omega) (by omega))
  refine ⟨out,?_,⟨counts.s.after all,?_,(kept 872 (by decide)).wordAt id.got,result.tick⟩,
    reg.keep (result.keep (by omega) (by omega)),all,?_⟩
  · unfold enroll
    apply step
    · exact fun _ => bumpInserts fun _ => LocalCHash.joinInserts (putInserts ..) (captureInserts ..)
    apply next
    · exact fun _ => LocalCHash.joinInserts (putInserts ..) (captureInserts ..)
    exact save.thenDo record
  · exact (kept 864 (by decide)).wordAt ((id.keep (by decide)).wordAt live.got)
  · rintro j ⟨addr,tick,blk,ev⟩
    rw [result.frame _ tick ev,w.frame _ (by simp only [inside]; omega),
      id.frame _ (by simp only [inside]; omega),live.frame _ (by simp only [inside]; omega)]

structure Pool (v : Visible) (m : Memory) (i : Nat) : Prop extends Counts v m i where
  bounded : i ≤ 2
  slots : ∀ j, j < i → word v m (block j) 8 = some (heap j)
  free : ∀ j, heap i ≤ j → j < 8208 → m j = .freed

structure Allocated (v : Visible) (m u : Memory) (i n : Nat) : Prop where
  pool : Pool v u (i+1)
  registered : Registered v u i n
  grant : LocalCMove.Writable u (heap i) n
  frame : ∀ j, Far i j → u j = m j

theorem freshRun (p : Policy) (pool : Pool v m i) (idx : i < 2) (pos : 0 < n) (limit : n ≤ 8) :
    ∃ u, Run v p (fresh v (heap i) n) m u ∧ Allocated v m u i n := by
  have lo : 8192 ≤ heap i := by unfold heap; omega
  have hi : heap i+8 ≤ 8208 := by unfold heap; omega
  have grant : LocalCCalloc.Grant v m (heap i) n :=
    ⟨by omega,by omega,by omega,pool.s.pub (by omega),fun j hj => pool.free _ (by omega) (by omega)⟩
  let u := LocalCCalloc.granted m (heap i) n
  obtain ⟨alloc,space,map⟩ := reserveRun p grant
  have prev (a : Nat) (h : a+8 ≤ 8192) : Same m u a 8 :=
    fun j hj => (LocalCCalloc.calloc grant).2.2.2 _ (by omega)
  have counts : Counts v u i := ⟨pool.s.after map, (prev 864 (by decide)).wordAt pool.live,
    (prev 872 (by decide)).wordAt pool.serial,(prev 888 (by decide)).wordAt pool.tick⟩
  obtain ⟨out,run,done⟩ := enrolled p counts idx limit
  have frame (j : Nat) (ok : Far i j) : out j = m j := by
    rw [done.frame j ok.1]
    have away := ok.2
    exact (LocalCCalloc.calloc grant).2.2.2 _ (by omega)
  refine ⟨out,?_,⟨done.counts,by omega,?_,?_⟩,done.registered,done.map.onRange space,frame⟩
  · unfold fresh
    rw [if_neg (by omega : n ≠ 0),if_neg (by omega : heap i ≠ 0)]
    apply Run.read pool.live
    · intro l
      split
      · exact LocalCHash.joinInserts (reserveInserts ..) (enrollInserts ..)
      · exact .stop
    rw [if_pos (by omega : i < 80)]
    exact alloc.thenDo run
  · intro j hj
    by_cases eq : j = i
    · exact eq.symm ▸ done.registered.pointer
    have same : Same m out (block j) 8 := by
      intro k hk
      apply frame
      unfold Far Untouched block event heap
      omega
    exact same.wordAt (pool.slots j (by omega))
  · intro j hj top
    rw [frame]
    · exact pool.free _ (by unfold heap at hj ⊢; omega) top
    · unfold Far Untouched event block heap
      unfold heap at hj
      omega

run_cmd do
  checkNativeProofAxioms ``enrollInserts
  checkNativeProofAxioms ``enrolled
  checkNativeProofAxioms ``freshRun

end NativeProof.LocalCPrepare
