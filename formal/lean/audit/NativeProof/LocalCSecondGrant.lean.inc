import LocalCSecondGrantRequest
import LocalCSecondGrantFresh

/-!
The grant consumes the next ID and a single event. The caller loads
the identity from the newly written Block and stores it in bucket_id,
then loads the registered pointer for its successful continuation.
-/
namespace NativeProof.LocalCSecondGrant
open LocalCFrame (Memory Visible Cell inside window)
open LocalCEvaluation (Policy Inserts)
open LocalCPrepare (Run Mapped Same block event image assignInserts assigned Untouched)
open LocalCGrant (allocate finishInserts)
open LocalCRegrant (Counts Registered Captured)
open LocalCCalloc (Grant)
open LocalCImages (Code)
open LocalCHash (loadInserts joinInserts)
open LocalCTest (word)
open LocalCMove (Writable)

structure Success (v : Visible) (m u : Memory) (i s : Nat) : Prop where
  counts : Counts v u (i+1) (s+1)
  registered : Registered v u i s 8208 48
  recorded : Captured u i s 8208 48
  header : window u ⟨block i,36⟩ = (image 8208 48 (s+1)).map Cell.byte
  id : word v u 7040 8 = some (s+1)
  request : word v u 7032 8 = some 48
  space : Writable u 8208 48
  zero : ∀ j, j < 48 → u (8208+j) = .byte 0
  map : Mapped m u
  frame : ∀ j, Untouched i j → (j < 7032 ∨ 7048 ≤ j) → (j < 8208 ∨ 8256 ≤ j) → u j = m j

variable {m u : Memory} {v : Visible} {i s refused : Nat}

theorem keepBlock (old : Registered v m i s 8208 48) (same : Same m u (block i) 36) :
    Registered v u i s 8208 48 := by
  have field (k : Nat) (hi : k+8 ≤ 36) : Same m u (block i+k) 8 := by
    intro j hj
    rw [Nat.add_assoc]
    exact same _ (by omega)
  exact ⟨(field 0 (by decide)).wordAt old.pointer,(field 8 (by decide)).wordAt old.size,
    (field 16 (by decide)).wordAt old.identity⟩

theorem keepEvent (old : Captured m i s 8208 48) (same : Same m u (event i) 32) :
    Captured u i s 8208 48 := by
  have body : LocalCHash.Same m u (event i+8) 24 := by
    intro j hj
    rw [Nat.add_assoc]
    exact same _ (by omega)
  exact ⟨(same 0 (by decide)).trans old.tag,body.image.trans old.data⟩

theorem granted (p : Policy) (counts : Counts v m i s) (idx : i ≤ 2) (limit : s ≤ 4)
    (active : word v m 880 4 = some 1) (empty : word v m 7032 8 = some 0)
    (atIndex : word v m 6976 8 = some refused) (ok : refused ≠ 1)
    (grant : Grant v m 8208 48) :
    ∃ u, Success v m u i s ∧ ∀ {k : Nat → Code} {t}, (∀ a, Inserts v (k a) (k a)) →
      Run v p (k 8208) u t → Run v p (allocate v k) m t := by
  obtain ⟨b,start,req⟩ := requested p counts.stat active empty atIndex
  have old : Counts v b i s := ⟨counts.stat.after start.map,
    (start.keep (by decide)).wordAt counts.live,
    (start.keep (by decide)).wordAt counts.serial,
    (start.keep (by decide)).wordAt counts.tick⟩
  have free : Grant v b 8208 48 := by
    refine ⟨grant.base,grant.nonempty,grant.bound,grant.exposed,?_⟩
    intro j hj
    rw [start.frame _ (by simp only [inside];omega)]
    exact grant.unused _ hj
  obtain ⟨c,created,changed,clear,alloc⟩ := freshRun p old idx limit free
  obtain ⟨u,write,last⟩ := assigned (a := 7040) (x := s+1) p created.counts.stat (by decide) (by omega)
  have endBlock : block i + 36 ≤ 7040 := by unfold block;omega
  have endEvent : event i + 32 ≤ 7040 := by unfold event;omega
  have same : Same c u (block i) 36 := last.keep (by omega)
  have reg := keepBlock created.registered same
  have saved : Same b c 7032 8 := by
    intro j hj
    apply created.frame
    unfold LocalCRegrant.Far Untouched block event
    omega
  refine ⟨u,⟨⟨created.counts.stat.after last.map,
    (last.keep (by decide)).wordAt created.counts.live,
    (last.keep (by decide)).wordAt created.counts.serial,
    (last.keep (by decide)).wordAt created.counts.tick⟩,
    reg,keepEvent created.entry (last.keep (by omega)),
    (LocalCHash.Same.image same).trans created.header,last.got,
    (saved.trans (last.keep (by decide))).wordAt start.got,last.map.onRange created.grant,
    ?_,start.map.trans (changed.trans last.map),?_⟩,?_⟩
  · intro j hj
    rw [last.frame _ (by simp only [inside];omega)]
    exact clear _ hj
  · intro j keep words outside
    rw [last.frame _ (by simp only [inside];omega),created.frame _ ⟨keep,outside⟩,
      start.frame _ (by simp only [inside];omega)]
  · intro k t add next
    apply req add
    rw [if_neg ok]
    apply alloc (finishInserts add)
    apply Run.read created.registered.identity
    · exact fun _ => joinInserts (assignInserts ..) (loadInserts add)
    exact write.thenDo (Run.read reg.pointer add next)

run_cmd do
  checkNativeProofAxioms ``keepBlock
  checkNativeProofAxioms ``keepEvent
  checkNativeProofAxioms ``granted

end NativeProof.LocalCSecondGrant
